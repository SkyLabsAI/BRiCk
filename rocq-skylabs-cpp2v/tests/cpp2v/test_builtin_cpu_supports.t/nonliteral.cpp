bool bad_nonliteral(const char *s) {
  return __builtin_cpu_supports(s);
}
