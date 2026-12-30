void g(int);

// The functions of test.cpp, with the `case` and `default` labels first.
int list(int e) {
  switch (e) {
  case 0: L: e = 1;
  case 1: case 2 ... 4: M: N: O: P: e = 2; break;
  case 5: [[likely]] e = 3; break;
  case 6: case 7: Q: R: [[unlikely]] g(e); goto L;
  default: S: goto O;
  }
  return e;
}

// The scope of the declaration goes on after the labeled statement.
int scope(int e) {
  int x = 1;
  switch (e) { case 0: L: M: int x; x = 2; e = x; }
  return e + x;
}

// A body that is not a compound statement.
void body(int e) {
  switch (e) case 0: default: L: M: g(1);
  switch (e) case 0: [[likely]] g(2);
  switch (e) N: g(3);
}

// Substatements of other statements, for example in Duff's device.
void nested(int e) {
  switch (e) {
  case 0:
    if (e) case 1: A: g(1); else case 2: [[likely]] g(2);
    while (e) case 3: B: g(3);
    do default: C: g(4); while (e);
    for (;;) case 4: D: { case 5: break; }
  }
}

// Value-dependent labels.
template<int X> int dependent(int e) {
  switch (e) { case X: case X + 1: L: M: return 1; default: [[likely]] return 2; }
}
int use() { return dependent<4>(5); }
