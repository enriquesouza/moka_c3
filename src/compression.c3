module moka;

import std::core;
import std::core::mem;
import std::core::mem::alloc;

extern fn CULongLong brotli_encoder_max_compressed_size(CULongLong input_size) @cname("BrotliEncoderMaxCompressedSize");
extern fn CInt brotli_encoder_compress(CInt quality, CInt lgwin, CInt mode, CULongLong input_size, void* input_buffer,
        CULongLong* encoded_size, void* encoded_buffer) @cname("BrotliEncoderCompress");
extern fn CInt brotli_decoder_decompress(CULongLong encoded_size, void* encoded_buffer, CULongLong* decoded_size,
        void* decoded_buffer) @cname("BrotliDecoderDecompress");

const CInt BROTLI_COMPRESSION_QUALITY = 5;
const CInt BROTLI_COMPRESSION_WINDOW = 22;
const CInt EPHEMERAL_BROTLI_QUALITY = 1;
const CInt EPHEMERAL_BROTLI_WINDOW = 20;
const sz EPHEMERAL_COMPRESS_MIN_BYTES = 2048;
const CInt BROTLI_MODE_GENERIC = 0;
const CInt BROTLI_FALSE = 0;
const CInt BROTLI_DECODER_RESULT_SUCCESS = 1;

struct CompressedBody
{
    String bytes;
    bool is_brotli;
}

excuse { BROTLI_INVALID_INPUT, BROTLI_COMPRESSION_FAILED, BROTLI_NOT_SMALLER }

fn char[]? encode_the_bytes_with_brotli(CInt quality, CInt lgwin, char[] input_bytes, char[] compressed_bytes) @private
{
    CULongLong encoded_byte_count = (CULongLong)compressed_bytes.len;
    if (brotli_encoder_compress(quality, lgwin, BROTLI_MODE_GENERIC, (CULongLong)input_bytes.len, (void*)input_bytes.ptr,
            &encoded_byte_count, (void*)compressed_bytes.ptr) == BROTLI_FALSE)
    {
        return BROTLI_COMPRESSION_FAILED~;
    }
    if (encoded_byte_count == 0 || encoded_byte_count >= (CULongLong)input_bytes.len)
    {
        return BROTLI_NOT_SMALLER~;
    }
    return compressed_bytes[:(sz)encoded_byte_count];
}

fn char[]? compress_the_bytes_with_brotli(Allocator allocator, char[] input_bytes)
{
    if (input_bytes.len <= 0 || input_bytes.ptr == null)
    {
        return BROTLI_INVALID_INPUT~;
    }
    CULongLong maximum_compressed_byte_count = brotli_encoder_max_compressed_size((CULongLong)input_bytes.len);
    if (maximum_compressed_byte_count == 0 || maximum_compressed_byte_count > (CULongLong)sz::max)
    {
        return BROTLI_COMPRESSION_FAILED~;
    }
    char[]? compressed_bytes = alloc::alloc_array_try(allocator, char, (sz)maximum_compressed_byte_count);
    if (catch err = compressed_bytes)
    {
        return err~;
    }
    defer catch alloc::free(allocator, compressed_bytes.ptr);
    char[]? compressed = encode_the_bytes_with_brotli(BROTLI_COMPRESSION_QUALITY, BROTLI_COMPRESSION_WINDOW,
            input_bytes, compressed_bytes);
    if (catch err = compressed)
    {
        return err~;
    }
    char[]? right_sized_bytes = alloc::realloc_array_try(allocator, compressed_bytes.ptr, char, compressed.len);
    if (catch err = right_sized_bytes)
    {
        return err~;
    }
    return right_sized_bytes;
}

fn CompressedBody compress_the_ephemeral_body(Allocator allocator, String raw_bytes, bool wants_brotli)
{
    CompressedBody answer = { .bytes = raw_bytes };
    if (!wants_brotli || raw_bytes.len < EPHEMERAL_COMPRESS_MIN_BYTES || raw_bytes.ptr == null)
    {
        return answer;
    }
    CULongLong maximum_compressed_byte_count = brotli_encoder_max_compressed_size((CULongLong)raw_bytes.len);
    if (maximum_compressed_byte_count == 0 || maximum_compressed_byte_count > (CULongLong)sz::max)
    {
        return answer;
    }
    char[]? compressed_room = alloc::alloc_array_try(allocator, char, (sz)maximum_compressed_byte_count);
    if (catch compressed_room)
    {
        return answer;
    }
    char[]? compressed = encode_the_bytes_with_brotli(EPHEMERAL_BROTLI_QUALITY, EPHEMERAL_BROTLI_WINDOW,
            (char[])raw_bytes, compressed_room);
    if (catch compressed)
    {
        alloc::free(allocator, compressed_room.ptr);
        return answer;
    }
    answer.bytes = (String)compressed;
    answer.is_brotli = true;
    return answer;
}
