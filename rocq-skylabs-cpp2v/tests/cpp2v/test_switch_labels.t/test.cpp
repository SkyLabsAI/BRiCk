void g(int);

// Labels and attributes before a `case` or `default` label.
int list(int e) {
  switch (e) {
  L: case 0: e = 1;
  M: N: case 1: O: case 2 ... 4: P: e = 2; break;
  [[likely]] case 5: e = 3; break;
  Q: [[unlikely]] case 6: R: case 7: g(e); goto L;
  S: default: goto O;
  }
  return e;
}

// The scope of the declaration goes on after the labeled statement.
int scope(int e) {
  int x = 1;
  switch (e) { L: M: case 0: int x; x = 2; e = x; }
  return e + x;
}

// A body that is not a compound statement.
void body(int e) {
  switch (e) L: case 0: M: default: g(1);
  switch (e) [[likely]] case 0: g(2);
  switch (e) N: g(3);
}

// Substatements of other statements, for example in Duff's device.
void nested(int e) {
  switch (e) {
  case 0:
    if (e) A: case 1: g(1); else [[likely]] case 2: g(2);
    while (e) B: case 3: g(3);
    do C: default: g(4); while (e);
    for (;;) D: case 4: { case 5: break; }
  }
}

// Value-dependent labels.
template<int X> int dependent(int e) {
  switch (e) { L: case X: M: case X + 1: return 1; [[likely]] default: return 2; }
}
int use() { return dependent<4>(5); }
