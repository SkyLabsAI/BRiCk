bool bad_unknown() {
  return __builtin_cpu_supports("not_a_real_feature");
}
