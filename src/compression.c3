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

fn sz encode_the_bytes_with_brotli(CInt quality, CInt lgwin, char* input_bytes, sz input_byte_count,
        char* compressed_bytes, sz compressed_capacity) @private
{
    CULongLong encoded_byte_count = (CULongLong)compressed_capacity;
    if (brotli_encoder_compress(quality, lgwin, BROTLI_MODE_GENERIC, (CULongLong)input_byte_count, (void*)input_bytes,
            &encoded_byte_count, (void*)compressed_bytes) == BROTLI_FALSE)
    {
        return 0;
    }
    if (encoded_byte_count == 0 || encoded_byte_count >= (CULongLong)input_byte_count)
    {
        return 0;
    }
    return (sz)encoded_byte_count;
}

fn char* compress_the_bytes_with_brotli(char* input_bytes, sz input_byte_count, sz* out_compressed_byte_count)
{
    if (out_compressed_byte_count != null)
    {
        *out_compressed_byte_count = 0;
    }
    if (input_bytes == null || input_byte_count == 0)
    {
        return null;
    }
    CULongLong maximum_compressed_byte_count = brotli_encoder_max_compressed_size((CULongLong)input_byte_count);
    if (maximum_compressed_byte_count == 0)
    {
        return null;
    }
    char* compressed_bytes = (char*)alloc::malloc(mem, (sz)maximum_compressed_byte_count);
    sz compressed_byte_count = encode_the_bytes_with_brotli(BROTLI_COMPRESSION_QUALITY, BROTLI_COMPRESSION_WINDOW,
            input_bytes, input_byte_count, compressed_bytes, (sz)maximum_compressed_byte_count);
    if (compressed_byte_count == 0)
    {
        alloc::free(mem, compressed_bytes);
        return null;
    }
    char* right_sized_bytes = (char*)alloc::realloc(mem, compressed_bytes, compressed_byte_count);
    if (out_compressed_byte_count != null)
    {
        *out_compressed_byte_count = compressed_byte_count;
    }
    return right_sized_bytes;
}

fn CompressedBody compress_the_ephemeral_body(Allocator allocator, String raw_bytes, bool wants_brotli)
{
    CompressedBody answer = { .bytes = raw_bytes };
    if (!wants_brotli || raw_bytes.len < EPHEMERAL_COMPRESS_MIN_BYTES)
    {
        return answer;
    }
    CULongLong maximum_compressed_byte_count = brotli_encoder_max_compressed_size((CULongLong)raw_bytes.len);
    if (maximum_compressed_byte_count == 0)
    {
        return answer;
    }
    char[] compressed_room = alloc::alloc_array(allocator, char, (sz)maximum_compressed_byte_count);
    sz compressed_byte_count = encode_the_bytes_with_brotli(EPHEMERAL_BROTLI_QUALITY, EPHEMERAL_BROTLI_WINDOW,
            raw_bytes.ptr, raw_bytes.len, compressed_room.ptr, compressed_room.len);
    if (compressed_byte_count == 0)
    {
        alloc::free(allocator, (void*)compressed_room.ptr);
        return answer;
    }
    answer.bytes = (String)compressed_room[:compressed_byte_count];
    answer.is_brotli = true;
    return answer;
}
