bool has_avx2() {
  return __builtin_cpu_supports("avx2");
}
