extern "C" int printf(const char*, ...);
struct VB { long v = 7; virtual int f() { return 0; } virtual void* who() { return this; } VB() {} virtual ~VB() {} };
struct L : virtual VB {
  long l = 3;
  int f() override { return 1; }
  void* who() override { return this; }
  L();
  ~L();
};
struct R : virtual VB { long r = 5; R() {} };
struct G : L, R { long g = 9; int f() override { return 2; } G() {
    VB* v = static_cast<R*>(this);
    printf("G ctor body: via R->VB f()=%d\n", v->f()); } ~G() {} };
L::L() { VB* v = this; printf("L ctor body: via VB f()=%d\n", v->f()); }
L::~L() { VB* v = this; printf("L dtor body: via VB f()=%d\n", v->f()); }
struct H : L, R { long h = 11; H() {} };  // L::f is the final overrider of VB::f in H
int main() {
  H h;
  VB* vr = static_cast<R*>(&h);
  printf("H: via R->VB f()=%d (expect 1: L::f, sibling)\n", vr->f());
  printf("H: who()==(L*)&h ? %d ; who-(char*)vr = %ld\n", vr->who() == (void*)static_cast<L*>(&h), (char*)vr->who() - (char*)vr);
  L l;
  VB* vl = &l;
  printf("L complete: who-(char*)vl = %ld\n", (char*)vl->who() - (char*)vl);
  { G g; }
  return 0;
}
