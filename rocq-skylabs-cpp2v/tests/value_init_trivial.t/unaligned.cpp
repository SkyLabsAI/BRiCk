struct Unaligned { __unaligned char x; };
int f() { Unaligned v = Unaligned(); return 0; }
