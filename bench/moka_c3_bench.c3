module moka_c3_bench;

import moka;
import std::core::dstring;
import std::core::mem;
import std::core::string;

ulong bench_sink @local;

CacheEngine* hit_engine @local;
CacheEngine* miss_engine @local;
CacheEngine* multi_engine @local;

String payload_1kb @local;
String payload_4kb @local;
String[64] multi_keys @local;

fn String build_bench_json_payload(sz target_bytes)
{
	DString buf;
	buf.init(mem, target_bytes + 256);
	buf.append("{\"items\":[");
	int idx = 0;
	while (buf.len() < target_bytes)
	{
		if (idx > 0)
		{
			buf.append(",");
		}
		buf.appendf("{\"id\":%d,\"code\":\"ITEM-%04d\",\"name\":\"Modular Widget Variant\",\"price\":49.95,\"available\":true}", idx + 1, idx + 1);
		idx++;
	}
	buf.append("]}");
	return buf.str_view();
}

fn String fill_1kb_body(void* ctx)
{
	(void)ctx;
	return payload_1kb;
}

fn void setup_moka_benchmarks() @init
{
	set_benchmark_module_warmup_iterations("moka_c3_bench", 5);
	set_benchmark_module_max_iterations("moka_c3_bench", 10000);
	set_benchmark_func_iterations("moka_c3_bench::cache_hit_hot", 50000);
	set_benchmark_func_iterations("moka_c3_bench::cache_miss_fill_1kb", 2000);
	set_benchmark_func_iterations("moka_c3_bench::brotli_compress_4kb_json", 2000);
	set_benchmark_func_iterations("moka_c3_bench::ephemeral_compress_4kb_json", 5000);
	set_benchmark_func_iterations("moka_c3_bench::cache_hit_64_keys_cycling", 50000);

	payload_1kb = build_bench_json_payload(1024);
	payload_4kb = build_bench_json_payload(4096);

	hit_engine = moka::create_the_cache_engine(256, 300);
	miss_engine = moka::create_the_cache_engine(64, 300);
	multi_engine = moka::create_the_cache_engine(256, 300);

	@pool()
	{
		CachedBody* warm = moka::get_or_fill_the_cache(hit_engine, "bench:hot", &fill_1kb_body, null);
		moka::release_the_cache_body(warm);

		for (int i = 0; i < 64; i++)
		{
			multi_keys[i] = string::format(mem, "bench:shard:%02d", i);
			CachedBody* view = moka::get_or_fill_the_cache(multi_engine, multi_keys[i], &fill_1kb_body, null);
			moka::release_the_cache_body(view);
		}
	};
}

ulong multi_key_cursor @local;

fn void cache_hit_hot() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		CachedBody* view = moka::get_or_fill_the_cache(hit_engine, "bench:hot", &fill_1kb_body, null);
		if (view != null)
		{
			acc += (ulong)view.raw.len + (ulong)view.brotli.len;
			moka::release_the_cache_body(view);
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void cache_miss_fill_1kb() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		moka::forget_the_cache_key(miss_engine, "bench:miss");
		@start_benchmark();
		CachedBody* view = moka::get_or_fill_the_cache(miss_engine, "bench:miss", &fill_1kb_body, null);
		if (view != null)
		{
			acc += (ulong)view.raw.len + (ulong)view.brotli.len;
			moka::release_the_cache_body(view);
		}
		@end_benchmark();
	};
	@volatile_store(bench_sink, acc);
}

fn void brotli_compress_4kb_json() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (try compressed = moka::compress_the_bytes_with_brotli(tmem, (char[])payload_4kb))
		{
			acc += (ulong)compressed.len;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void ephemeral_compress_4kb_json() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		CompressedBody body = moka::compress_the_ephemeral_body(tmem, payload_4kb, true);
		acc += (ulong)body.bytes.len;
		if (body.is_brotli)
		{
			acc += 1;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void cache_hit_64_keys_cycling() @benchmark
{
	ulong acc = bench_sink;
	sz idx = (sz)(multi_key_cursor & 63);
	multi_key_cursor++;
	@pool()
	{
		CachedBody* view = moka::get_or_fill_the_cache(multi_engine, multi_keys[idx], &fill_1kb_body, null);
		if (view != null)
		{
			acc += (ulong)view.raw.len + (ulong)view.brotli.len;
			moka::release_the_cache_body(view);
		}
	};
	@volatile_store(bench_sink, acc);
}
