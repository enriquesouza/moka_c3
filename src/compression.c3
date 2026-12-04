// moka/compression — compressTheBytesWithBrotli, the ONE brotli compression
// home of this library. Compression happens ONCE per cache fill, never per
// request: the Rust ground truth measured that compressing per response would
// cap a one-core box at a fraction of its throughput.
//
// The encoder settings mirror the Rust moka-style cache twin exactly: quality
// 5, lgwin 22. The result is kept only when it is strictly smaller than the
// input, like the Rust twin's `compress` helper does; when it is not, this
// gives back null and the caller keeps the raw bytes alone.
//
// The compressed bytes are long-lived cache-entry material, so they come from
// the global heap allocator (never from a request @pool — a request pool dies
// with the response, and these bytes must outlive every request that reads
// them).
//
// Gives back the heap-owned compressed bytes and writes their length into
// *outCompressedByteCount, or null when the input is empty, the encoder
// failed, or the compressed form is not smaller. The caller frees the bytes
// with alloc::free(mem, ...) (the cache entry disposer is that one owner).
//
// C3 shape notes against the C twin: the brotli one-shot C functions are
// declared as FFI externs with the @cname POSTFIX spelling and CInt/CULongLong
// parameter types (size_t travels as CULongLong, BROTLI_BOOL and
// BrotliDecoderResult travel as CInt); the brotli DECODER extern lives here
// too because this module is the ONE brotli home and the test suites decode
// through it. The allocation-failure arms are gone: the C3 allocator aborts,
// so only the policy refusals (empty input, encoder failure, not-smaller)
// answer null.

module moka;

import std::core;
import std::core::mem::alloc;

// -- brotli FFI surface (one-shot encoder + decoder; project.json links
//    brotlienc and brotlidec) -------------------------------------------------

extern fn CULongLong brotliEncoderMaxCompressedSize(CULongLong inputSize) @cname("BrotliEncoderMaxCompressedSize");
extern fn CInt brotliEncoderCompress(CInt quality, CInt lgwin, CInt mode, CULongLong inputSize, void* inputBuffer,
        CULongLong* encodedSize, void* encodedBuffer) @cname("BrotliEncoderCompress");
extern fn CInt brotliDecoderDecompress(CULongLong encodedSize, void* encodedBuffer, CULongLong* decodedSize,
        void* decodedBuffer) @cname("BrotliDecoderDecompress");

// The two encoder numbers are pinned by the Rust ground truth (the moka-style
// cache twin's brotli helper): BROTLI_QUALITY = 5 and BROTLI_WINDOW = 22.
// They must not drift, or the C3 port serves wire-different bytes.
const CInt BROTLI_COMPRESSION_QUALITY = 5;
const CInt BROTLI_COMPRESSION_WINDOW = 22;
// BrotliEncoderMode's generic mode (brotli/encode.h BROTLI_MODE_GENERIC = 0).
const CInt BROTLI_MODE_GENERIC = 0;
// BROTLI_BOOL's false (brotli/types.h): the encoder answers 1 on success.
const CInt BROTLI_FALSE = 0;
// BrotliDecoderResult's success (brotli/decode.h BROTLI_DECODER_RESULT_SUCCESS = 1).
const CInt BROTLI_DECODER_RESULT_SUCCESS = 1;

fn char* compressTheBytesWithBrotli(char* inputBytes, sz inputByteCount, sz* outCompressedByteCount)
{
    *outCompressedByteCount = 0;
    if (inputBytes == null || inputByteCount == 0)
    {
        return null;
    }
    CULongLong maximumCompressedByteCount = brotliEncoderMaxCompressedSize((CULongLong)inputByteCount);
    if (maximumCompressedByteCount == 0)
    {
        return null;
    }
    char* compressedBytes = (char*)alloc::malloc(mem, (sz)maximumCompressedByteCount);
    CULongLong compressedByteCount = maximumCompressedByteCount;
    if (brotliEncoderCompress(BROTLI_COMPRESSION_QUALITY, BROTLI_COMPRESSION_WINDOW, BROTLI_MODE_GENERIC,
            (CULongLong)inputByteCount, (void*)inputBytes, &compressedByteCount, (void*)compressedBytes) == BROTLI_FALSE)
    {
        alloc::free(mem, compressedBytes);
        return null;
    }
    if (compressedByteCount >= (CULongLong)inputByteCount || compressedByteCount == 0)
    {
        /* The zero arm is defensive: a compressor that "succeeds" with no bytes
           would reach the shrink below, and a zero-byte realloc frees the
           block — the caller would then own a freed pointer (a double free at
           the cache entry's dispose). */
        alloc::free(mem, compressedBytes);
        return null;
    }
    char* rightSizedBytes = (char*)alloc::realloc(mem, compressedBytes, (sz)compressedByteCount);
    *outCompressedByteCount = (sz)compressedByteCount;
    return rightSizedBytes;
}
