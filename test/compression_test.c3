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
fn bool fill_with_the_random_bytes(char* destination_bytes, sz destination_byte_count)
{
    CFile random_source = libc::fopen("/dev/urandom", "rb");
    if (random_source == null)
    {
        return false;
    }
    bool filled = libc::fread((void*)destination_bytes, 1, (usz)destination_byte_count, random_source) == (usz)destination_byte_count;
    libc::fclose(random_source);
    return filled;
}

fn void fill_with_the_pattern_text(char* destination_bytes, sz destination_byte_count)
{
    foreach (i, destination_byte : destination_bytes[:destination_byte_count])
    {
        destination_bytes[i] = PATTERN_TEXT[i % PATTERN_TEXT.len];
    }
}

fn void check_the_decoded_bytes_match_the_input(char* compressed_bytes, sz compressed_byte_count, char* input_bytes, sz input_byte_count)
{
    char* decompressed_bytes = (char*)alloc::malloc(mem, input_byte_count);
    CULongLong decoded_byte_count = (CULongLong)input_byte_count;
    CInt decode_result = brotli_decoder_decompress((CULongLong)compressed_byte_count, (void*)compressed_bytes,
            &decoded_byte_count, (void*)decompressed_bytes);
    assert(decode_result == BROTLI_DECODER_RESULT_SUCCESS, "the compressed bytes must decode");
    assert((sz)decoded_byte_count == input_byte_count, "the decoded length must match the input length");
    assert(mem::equals(decompressed_bytes, (void*)input_bytes, input_byte_count), "the decoded bytes must match the input bytes");
    alloc::free(mem, decompressed_bytes);
}

fn void probe_a_compressible_body_round_trips() @test
{
    char* input_bytes = (char*)alloc::malloc(mem, ROUNDTRIP_INPUT_BYTE_COUNT);
    fill_with_the_pattern_text(input_bytes, ROUNDTRIP_INPUT_BYTE_COUNT);

    sz compressed_byte_count = 0;
    char* compressed_bytes = compress_the_bytes_with_brotli(input_bytes, ROUNDTRIP_INPUT_BYTE_COUNT, &compressed_byte_count);
    assert(compressed_bytes != null, "the compressible body must compress");
    assert(compressed_byte_count > 0, "the compressed body must carry bytes");
    assert(compressed_byte_count < ROUNDTRIP_INPUT_BYTE_COUNT, "the compressed body must be strictly smaller");
    check_the_decoded_bytes_match_the_input(compressed_bytes, compressed_byte_count, input_bytes, ROUNDTRIP_INPUT_BYTE_COUNT);

    /* Brotli is deterministic: a second run gives the very same bytes. */
    sz second_compressed_byte_count = 0;
    char* second_compressed_bytes = compress_the_bytes_with_brotli(input_bytes, ROUNDTRIP_INPUT_BYTE_COUNT, &second_compressed_byte_count);
    assert(second_compressed_bytes != null, "the second compression must succeed");
    assert(second_compressed_byte_count == compressed_byte_count, "both runs must agree on the length");
    assert(mem::equals(second_compressed_bytes, (void*)compressed_bytes, compressed_byte_count), "both runs must agree on the bytes");

    alloc::free(mem, second_compressed_bytes);
    alloc::free(mem, compressed_bytes);
    alloc::free(mem, input_bytes);
}

fn void probe_nil_and_empty_inputs_give_null() @test
{
    char* some_bytes = (char*)"some bytes".ptr;
    sz output_byte_count = 7;
    assert(compress_the_bytes_with_brotli(null, 10, &output_byte_count) == null, "a null input is refused");
    assert(output_byte_count == 0, "a refused compression writes no length");
    assert(compress_the_bytes_with_brotli(some_bytes, 0, &output_byte_count) == null, "an empty input is refused");
    assert(output_byte_count == 0, "an empty refusal writes no length");
}

fn void probe_a_null_out_pointer_is_tolerated() @test
{
    char* input_bytes = (char*)alloc::malloc(mem, THRESHOLD_INPUT_BYTE_COUNT);
    mem::set(input_bytes, 'y', THRESHOLD_INPUT_BYTE_COUNT);

    char* compressed_bytes = compress_the_bytes_with_brotli(input_bytes, THRESHOLD_INPUT_BYTE_COUNT, null);
    assert(compressed_bytes != null, "the threshold body must compress with a null out pointer");
    assert(compress_the_bytes_with_brotli(null, 10, null) == null, "a null input with a null out pointer is refused");
    assert(compress_the_bytes_with_brotli(input_bytes, 0, null) == null, "an empty input with a null out pointer is refused");

    alloc::free(mem, compressed_bytes);
    alloc::free(mem, input_bytes);
}

fn void probe_incompressible_input_is_refused() @test
{
    char* random_bytes = (char*)alloc::malloc(mem, RANDOM_INPUT_BYTE_COUNT);
    assert(fill_with_the_random_bytes(random_bytes, RANDOM_INPUT_BYTE_COUNT), "urandom must fill the body");

    sz compressed_byte_count = 0;
    /* Random bytes cannot shrink; the policy keeps the raw bytes alone. */
    assert(compress_the_bytes_with_brotli(random_bytes, RANDOM_INPUT_BYTE_COUNT, &compressed_byte_count) == null,
            "an incompressible body is refused");
    assert(compressed_byte_count == 0, "a refused compression writes no length");

    alloc::free(mem, random_bytes);
}

fn void probe_the_result_is_strictly_smaller_at_the_policy_threshold() @test
{
    char* input_bytes = (char*)alloc::malloc(mem, THRESHOLD_INPUT_BYTE_COUNT);
    mem::set(input_bytes, 'y', THRESHOLD_INPUT_BYTE_COUNT);

    sz compressed_byte_count = 0;
    char* compressed_bytes = compress_the_bytes_with_brotli(input_bytes, THRESHOLD_INPUT_BYTE_COUNT, &compressed_byte_count);
    assert(compressed_bytes != null, "the threshold body must compress");
    assert(compressed_byte_count < THRESHOLD_INPUT_BYTE_COUNT, "the threshold body must shrink strictly");
    check_the_decoded_bytes_match_the_input(compressed_bytes, compressed_byte_count, input_bytes, THRESHOLD_INPUT_BYTE_COUNT);

    alloc::free(mem, compressed_bytes);
    alloc::free(mem, input_bytes);
}
