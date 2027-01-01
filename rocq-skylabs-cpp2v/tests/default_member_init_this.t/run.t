cpp2v prints a default member initializer in an initializer list as
Edefault_init: `this` in it is the object in initialization, not that of the
function. The type checker gives `this` the class of the list, so the generated
files check that each list has the node where it is necessary.

  $ check_cpp2v_versions test.cpp 17 20
  cpp2v -v -check-types -o test_17_cpp.v test.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_17_cpp.v
  cpp2v -v -check-types -o test_20_cpp.v test.cpp -- -std=c++20 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix test_20_cpp.v

Nothing is unsupported.

  $ grep -c Eunsupported test_*_cpp.v
  test_17_cpp.v:0
  test_20_cpp.v:0
  [1]

The number of elements of initializer lists that are default member
initializers. Edefault_init_expr is the member initializer of a constructor,
also of the implicit constructor of a local class.

  $ for v in 17 20; do tr -s ' \n' ' ' < test_${v}_cpp.v | grep -o -E 'Edefault_init(_expr)? ' | sort | uniq -c | sed 's/^ *//; s/ *$//'; done
  37 Edefault_init
  25 Edefault_init_expr
  37 Edefault_init
  25 Edefault_init_expr

The elements of the lists of `Agg` and `Tmpl`. The explicit element `a` in
`Agg::g` does not have the node.

  $ tr -s ' \n' ' ' < test_17_cpp.v | sed -E 's/ t[0-9]+\)/ t_)/g' | grep -o -E 'Einitlist \( ?\(Eint 7%Z Tint\) :: \((Edefault_init \()?Ecast Cl2r \(Emember true \(Ethis t_\)' | sed -E 's/\( \(/((/' | sort | uniq -c | sed 's/^ *//'
  1 Einitlist ((Eint 7%Z Tint) :: (Ecast Cl2r (Emember true (Ethis t_)
  7 Einitlist ((Eint 7%Z Tint) :: (Edefault_init (Ecast Cl2r (Emember true (Ethis t_)

The constants of the enclosing function, in the list of `constants`, in the
implicit constructor of its class and in the constructor in `constructor`. The
operand of `sizeof` is not a constant.

  $ tr -s ' \n' ' ' < test_20_cpp.v | sed -E 's/ t[0-9]+/ t_/g; s/ n[0-9]+/ n_/g' | grep -o -E 'Edefault_init(_expr)? \((Eint 4|Ebool|Efloat|Ecast \(C(integral|null)|Esizeof)[^:]*' | sed 's/ *$//' | sort -u
  Edefault_init (Ebool true))
  Edefault_init (Ecast (Cintegral Tchar) (Eunop Uminus (Eint 3%Z Tint) Tint)))
  Edefault_init (Efloat_of_bits float_type.Fdouble 4609434218613702656%Z))
  Edefault_init (Eint 43%Z Tint))
  Edefault_init (Esizeof (inr (Eunevaluated_var "arr" (Tarray Tint 6))) Tulong))
  Edefault_init_expr (Ebool true)))
  Edefault_init_expr (Ecast (Cintegral Tchar) (Eunop Uminus (Eint 3%Z Tint) Tint))))
  Edefault_init_expr (Efloat_of_bits float_type.Fdouble 4609434218613702656%Z)))
  Edefault_init_expr (Eint 43%Z Tint)))
  Edefault_init_expr (Eint 44%Z Tint)))
  Edefault_init_expr (Esizeof (inr (Eunevaluated_var "arr" (Tarray Tint 6))) Tulong)))

The variable `own` of the initializer keeps its name, and the element with
undefined behavior has no value.

  $ tr -s ' \n' ' ' < test_20_cpp.v | grep -o -E '\((Evar|Eunevaluated_var) "(own|arr)"' | sort | uniq -c | sed 's/^ *//'
  7 (Eunevaluated_var "arr"
  2 (Evar "arr"
  6 (Evar "own"

Default arguments: the constants of the enclosing function, and no name of
another variable. `a` is an earlier parameter.

  $ tr -s ' \n' ' ' < test_20_cpp.v | sed -E 's/ t[0-9]+/ t_/g' | grep -o -E 'Eimplicit \((Ecast [^(]* )?\(?(Eint (4[5-9]|50)|Evar|Esizeof)[^:]*' | sed 's/ *$//' | sort | uniq -c | sed 's/^ *//'
  5 Eimplicit (Eint 45%Z Tint))
  1 Eimplicit (Eint 48%Z Tint))
  1 Eimplicit (Eint 49%Z Tint))
  1 Eimplicit (Eint 50%Z Tint))
  2 Eimplicit (Esizeof (inr (Eunevaluated_var "a" Tint)) Tulong))
  1 Eimplicit (Esizeof (inr (Eunevaluated_var "arr" (Qconst t_))) Tulong))

The constants of `computed` have no value:

  $ tr -s ' \n' ' ' < test_20_cpp.v | grep -o -E '\(Eunevaluated_var "k[0-9]?"' | sort | uniq -c | sed 's/^ *//'
  2 (Eunevaluated_var "k"
  2 (Eunevaluated_var "k0"
  2 (Eunevaluated_var "k1"
  2 (Eunevaluated_var "k2"
  2 (Eunevaluated_var "k3"
  2 (Eunevaluated_var "k4"
