# Map runtime results to subobject locations, compare clang and gcc, and
# write Rocq checks for dyncast_loc.
import sys, json
from gen import H, cpp_classes

def parse(path, h):
    runs = {}  # (cls, run) -> {"S": {i: off}, "C": [(i, t, off|None)]}
    for line in open(path):
        w = line.split()
        if w[0] == "S":
            runs.setdefault((w[1], int(w[2])), {"S": {}, "C": []})["S"][int(w[3])] = int(w[4])
        elif w[0] == "C":
            off = None if w[5] == "null" else int(w[5])
            runs.setdefault((w[1], int(w[2])), {"S": {}, "C": []})["C"].append((int(w[3]), w[4], off))
    res = {}  # (cls, i, t) -> set of results (None, x-index, or "?")
    for (k, r), d in runs.items():
        subs = h.subobjects(k)
        for (i, t, off) in d["C"]:
            if off is None: x = None
            else:
                ms = [j for j, l in enumerate(subs) if h.loc_class(k, l) == t and d["S"].get(j) == off]
                x = ms[0] if len(ms) == 1 else "?"
            res.setdefault((k, i, t), set()).add(x)
    return res

def rq(s): return f'"{s}"%cpp_name'
def vloc(l):
    t, p = l
    tt = "None" if t is None else f"(Some {rq(t)})"
    return f"({tt}, [{'; '.join(rq(b) for b in p)}])"

if __name__ == "__main__":
    seed = int(sys.argv[1])
    cl = json.load(open(f"h{seed}.json"))
    h = H(cl)
    rc = parse(f"h{seed}.clang.out", h)
    rg = parse(f"h{seed}.gcc.out", h)
    rl = parse(f"h{seed}.libcxx.out", h)
    for key in sorted(set(rc) | set(rl)):
        if rc.get(key) != rl.get(key):
            print(f"(* libstdc++/libc++ differ at {key}: {rc.get(key)} vs {rl.get(key)} *)")
    notes = []
    if rc != rg:
        for key in sorted(set(rc) | set(rg)):
            if rc.get(key) != rg.get(key):
                notes.append(f"(* clang/gcc differ at {key}: {rc.get(key)} vs {rg.get(key)} *)")
    checks = []
    for (k, i, t), xs in sorted(rc.items()):
        if len(xs) != 1 or "?" in xs:
            notes.append(f"(* unmapped or unstable {(k, i, t)}: {xs} *)")
            continue
        if rg.get((k, i, t)) != xs: continue
        x = next(iter(xs))
        subs = h.subobjects(k)
        v = subs[i]
        mdc = [k] + ([v[0]] if v[0] else []) + v[1]
        exp = "None" if x is None else f"Some ({vloc(v)}, {vloc(subs[x])})"
        checks.append(f"([{'; '.join(rq(c) for c in mdc)}], {rq(t)}, {exp})")
    src = " ".join(cpp_classes(h, False))
    print("\n".join(notes))
    print(f"cpp.prog src{seed} prog cpp:{{{{ {src} }}}}.")
    print(f"Definition checks{seed} : list (list globname * globname * option (vloc * vloc)) := [")
    print(";\n".join("  " + c for c in checks))
    print("].")
    print(f"Eval vm_compute in (length checks{seed}, bad src{seed} checks{seed}).")
