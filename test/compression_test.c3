// moka/compression_test — the ONE brotli compression suite. It ports the C
// twin's test_compression.c whole: compressTheBytesWithBrotli — a
// compressible body round-trips through the brotli DECODER (-lbrotlidec), the
// result is strictly smaller, two runs give identical bytes (brotli is
// deterministic), null and empty inputs give null, and incompressible input
// is refused per the module policy (the compressed form is never kept when it
// is not strictly smaller).
//
// The C twin read a random-bytes helper for the incompressible-input case;
// the random module is not ported, so this file carries the one /dev/urandom
// read helper both cache suites share (the engine suite's
// incompressible-policy case reads it too — the DRY law applies to probe
// code).

module moka;

import std::core;
import libc;
import std::core::mem::alloc;
import std::core::mem;

const sz ROUNDTRIP_INPUT_BYTE_COUNT = 100000;
const sz THRESHOLD_INPUT_BYTE_COUNT = 1024;
const sz RANDOM_INPUT_BYTE_COUNT = 16384;
/* 20 bytes, repeats evenly into 100000 */
const String PATTERN_TEXT = "moka::body::pattern;";

/* The one random-bytes read both cache suites use (the C twin's random
   helper): one /dev/urandom slurp, true when the destination filled whole. */
fn bool fillWithTheRandomBytes(char* destinationBytes, sz destinationByteCount)
{
    CFile randomSource = libc::fopen("/dev/urandom", "rb");
    if (randomSource == null)
    {
        return false;
    }
    bool filled = libc::fread((void*)destinationBytes, 1, (usz)destinationByteCount, randomSource) == (usz)destinationByteCount;
    libc::fclose(randomSource);
    return filled;
}

fn void fillWithThePatternText(char* destinationBytes, sz destinationByteCount)
{
    foreach (i, destinationByte : destinationBytes[:destinationByteCount])
    {
        destinationBytes[i] = PATTERN_TEXT[i % PATTERN_TEXT.len];
    }
}

fn void checkTheDecodedBytesMatchTheInput(char* compressedBytes, sz compressedByteCount, char* inputBytes, sz inputByteCount)
{
    char* decompressedBytes = (char*)alloc::malloc(mem, inputByteCount);
    CULongLong decodedByteCount = (CULongLong)inputByteCount;
    CInt decodeResult = brotliDecoderDecompress((CULongLong)compressedByteCount, (void*)compressedBytes,
            &decodedByteCount, (void*)decompressedBytes);
    assert(decodeResult == BROTLI_DECODER_RESULT_SUCCESS, "the compressed bytes must decode");
    assert((sz)decodedByteCount == inputByteCount, "the decoded length must match the input length");
    assert(mem::equals(decompressedBytes, (void*)inputBytes, inputByteCount), "the decoded bytes must match the input bytes");
    alloc::free(mem, decompressedBytes);
}

fn void probeACompressibleBodyRoundTrips() @test
{
    char* inputBytes = (char*)alloc::malloc(mem, ROUNDTRIP_INPUT_BYTE_COUNT);
    fillWithThePatternText(inputBytes, ROUNDTRIP_INPUT_BYTE_COUNT);

    sz compressedByteCount = 0;
    char* compressedBytes = compressTheBytesWithBrotli(inputBytes, ROUNDTRIP_INPUT_BYTE_COUNT, &compressedByteCount);
    assert(compressedBytes != null, "the compressible body must compress");
    assert(compressedByteCount > 0, "the compressed body must carry bytes");
    assert(compressedByteCount < ROUNDTRIP_INPUT_BYTE_COUNT, "the compressed body must be strictly smaller");
    checkTheDecodedBytesMatchTheInput(compressedBytes, compressedByteCount, inputBytes, ROUNDTRIP_INPUT_BYTE_COUNT);

    /* Brotli is deterministic: a second run gives the very same bytes. */
    sz secondCompressedByteCount = 0;
    char* secondCompressedBytes = compressTheBytesWithBrotli(inputBytes, ROUNDTRIP_INPUT_BYTE_COUNT, &secondCompressedByteCount);
    assert(secondCompressedBytes != null, "the second compression must succeed");
    assert(secondCompressedByteCount == compressedByteCount, "both runs must agree on the length");
    assert(mem::equals(secondCompressedBytes, (void*)compressedBytes, compressedByteCount), "both runs must agree on the bytes");

    alloc::free(mem, secondCompressedBytes);
    alloc::free(mem, compressedBytes);
    alloc::free(mem, inputBytes);
}

fn void probeNilAndEmptyInputsGiveNull() @test
{
    char* someBytes = (char*)"some bytes".ptr;
    sz outputByteCount = 7;
    assert(compressTheBytesWithBrotli(null, 10, &outputByteCount) == null, "a null input is refused");
    assert(outputByteCount == 0, "a refused compression writes no length");
    assert(compressTheBytesWithBrotli(someBytes, 0, &outputByteCount) == null, "an empty input is refused");
    assert(outputByteCount == 0, "an empty refusal writes no length");
}

fn void probeIncompressibleInputIsRefused() @test
{
    char* randomBytes = (char*)alloc::malloc(mem, RANDOM_INPUT_BYTE_COUNT);
    assert(fillWithTheRandomBytes(randomBytes, RANDOM_INPUT_BYTE_COUNT), "urandom must fill the body");

    sz compressedByteCount = 0;
    /* Random bytes cannot shrink; the policy keeps the raw bytes alone. */
    assert(compressTheBytesWithBrotli(randomBytes, RANDOM_INPUT_BYTE_COUNT, &compressedByteCount) == null,
            "an incompressible body is refused");
    assert(compressedByteCount == 0, "a refused compression writes no length");

    alloc::free(mem, randomBytes);
}

fn void probeTheResultIsStrictlySmallerAtThePolicyThreshold() @test
{
    char* inputBytes = (char*)alloc::malloc(mem, THRESHOLD_INPUT_BYTE_COUNT);
    mem::set(inputBytes, 'y', THRESHOLD_INPUT_BYTE_COUNT);

    sz compressedByteCount = 0;
    char* compressedBytes = compressTheBytesWithBrotli(inputBytes, THRESHOLD_INPUT_BYTE_COUNT, &compressedByteCount);
    assert(compressedBytes != null, "the threshold body must compress");
    assert(compressedByteCount < THRESHOLD_INPUT_BYTE_COUNT, "the threshold body must shrink strictly");
    checkTheDecodedBytesMatchTheInput(compressedBytes, compressedByteCount, inputBytes, THRESHOLD_INPUT_BYTE_COUNT);

    alloc::free(mem, compressedBytes);
    alloc::free(mem, inputBytes);
}
