# Random class hierarchies for a differential test of dyncast_loc against
# the dynamic_cast of clang and gcc (Itanium ABI).
import random, sys, json

def gen(seed, n):
    rnd = random.Random(seed)
    classes = []
    for i in range(n):
        name = f"H{seed}_{i}"
        k = rnd.choice([1, 1, 2, 2, 3]) if i > 1 else 0
        cands = list(range(i))
        rnd.shuffle(cands)
        bases = []
        for j in cands[:k]:
            virt = rnd.random() < 0.45
            acc = rnd.choices(["public", "private", "protected"], [0.6, 0.25, 0.15])[0]
            bases.append((classes[j]["name"], virt, acc))
        classes.append({"name": name, "bases": bases})
    return classes

class H:
    def __init__(self, classes):
        self.cls = {c["name"]: c for c in classes}
        self.order = [c["name"] for c in classes]
    def nv_paths(self, k):
        out = [[]]
        for (b, v, a) in self.cls[k]["bases"]:
            if not v:
                out += [[b] + p for p in self.nv_paths(b)]
        return out
    def vbases(self, k):
        s = []
        for (b, v, a) in self.cls[k]["bases"]:
            if v and b not in s: s.append(b)
            for m in self.vbases(b):
                if m not in s: s.append(m)
        return s
    def subobjects(self, k):
        return [(None, p) for p in self.nv_paths(k)] + \
               [(m, p) for m in self.vbases(k) for p in self.nv_paths(m)]
    def loc_class(self, k, l):
        t, p = l
        return p[-1] if p else (t or k)
    def count(self, k, b):
        return sum(1 for l in self.subobjects(k) if self.loc_class(k, l) == b)
    def is_base(self, s, t):
        return any(self.loc_class(s, l) == t for l in self.subobjects(s) if l != (None, []))
    def chain(self, k, l):
        t, p = l
        e, cur = "this", k
        if t:
            if self.count(cur, t) != 1: return None
            e, cur = f"((::{t}*)({e}))", t
        for b in p:
            if self.count(cur, b) != 1: return None
            e, cur = f"((::{b}*)({e}))", b
        return e

def cpp_classes(h, with_ctor):
    # Every class is a friend of every other class: a class with a private
    # virtual base can then still be derived from (the most-derived class
    # calls the destructor of each virtual base).
    out = ["struct " + k + ";" for k in h.order]
    for k in h.order:
        bs = ", ".join(f"{a} {'virtual ' if v else ''}::{b}" for (b, v, a) in h.cls[k]["bases"])
        fr = " ".join(f"friend struct ::{o};" for o in h.order if o != k)
        out.append(f"struct {k}{' : ' + bs if bs else ''} {{ {fr} int f_{k} = 0; virtual ~{k}() {{}}{f' {k}();' if with_ctor else ''} }};")
    return out

def harness(h):
    lines = ["#include <cstdio>", "static int run = 0;"] + cpp_classes(h, True)
    for k in h.order:
        lines.append(f"{k}::{k}() {{")
        lines.append("  int r = run++; char* base = (char*)this;")
        subs = h.subobjects(k)
        for i, l in enumerate(subs):
            e = h.chain(k, l)
            if e is None: continue
            lines.append(f'  std::printf("S {k} %d {i} %ld\\n", r, (long)((char*)({e}) - base));')
        for i, l in enumerate(subs):
            e = h.chain(k, l)
            if e is None: continue
            s = h.loc_class(k, l)
            for t in h.order:
                if t == s or h.is_base(s, t): continue
                lines.append(f'  {{ void* q = (void*)dynamic_cast<::{t}*>({e}); if (q) std::printf("C {k} %d {i} {t} %ld\\n", r, (long)((char*)q - base)); else std::printf("C {k} %d {i} {t} null\\n", r); }}')
        lines.append("}")
    lines.append("int main() {")
    for k in h.order:
        lines.append(f"  {{ {k} x; }}")
    lines.append("}")
    return "\n".join(lines) + "\n"

if __name__ == "__main__":
    seed, n, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    cl = gen(seed, n)
    h = H(cl)
    json.dump(cl, open(f"{outdir}/h{seed}.json", "w"))
    open(f"{outdir}/h{seed}.cpp", "w").write(harness(h))
