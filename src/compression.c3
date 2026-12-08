module moka;

import std::core;
import std::core::mem::alloc;

extern fn CULongLong brotli_encoder_max_compressed_size(CULongLong input_size) @cname("BrotliEncoderMaxCompressedSize");
extern fn CInt brotli_encoder_compress(CInt quality, CInt lgwin, CInt mode, CULongLong input_size, void* input_buffer,
        CULongLong* encoded_size, void* encoded_buffer) @cname("BrotliEncoderCompress");
extern fn CInt brotli_decoder_decompress(CULongLong encoded_size, void* encoded_buffer, CULongLong* decoded_size,
        void* decoded_buffer) @cname("BrotliDecoderDecompress");

const CInt BROTLI_COMPRESSION_QUALITY = 5;
const CInt BROTLI_COMPRESSION_WINDOW = 22;
const CInt BROTLI_MODE_GENERIC = 0;
const CInt BROTLI_FALSE = 0;
const CInt BROTLI_DECODER_RESULT_SUCCESS = 1;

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
    CULongLong compressed_byte_count = maximum_compressed_byte_count;
    if (brotli_encoder_compress(BROTLI_COMPRESSION_QUALITY, BROTLI_COMPRESSION_WINDOW, BROTLI_MODE_GENERIC,
            (CULongLong)input_byte_count, (void*)input_bytes, &compressed_byte_count, (void*)compressed_bytes) == BROTLI_FALSE)
    {
        alloc::free(mem, compressed_bytes);
        return null;
    }
    if (compressed_byte_count >= (CULongLong)input_byte_count || compressed_byte_count == 0)
    {
        alloc::free(mem, compressed_bytes);
        return null;
    }
    char* right_sized_bytes = (char*)alloc::realloc(mem, compressed_bytes, (sz)compressed_byte_count);
    if (out_compressed_byte_count != null)
    {
        *out_compressed_byte_count = (sz)compressed_byte_count;
    }
    return right_sized_bytes;
}
