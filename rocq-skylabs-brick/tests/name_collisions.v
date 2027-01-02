Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import stdpp.fin_maps.

(** * Names of overloads and template instances

A function type loses <<noexcept>> and a nested pointer loses <<__restrict>>
in BRiCk. The key of the name preserves the distinction (SkyLabsAI/BRiCk#633). *)

cpp.prog tu flags "-std=c++20" prog cpp:{{
  struct C {
    int f(void ( *)());
    int f(void ( *)() noexcept) { return 1; }
    int h(int **);
    int h(int *__restrict *) { return 2; }
  };

  template <class T> struct Tag { int a; };
  Tag<int **> u{3};
  Tag<int *__restrict *> v{4};
  Tag<void ( *)()> x{1};
  Tag<void ( *)() noexcept> y{2};
  Tag<int> ok{0};

  template <class T> int r(T) { return 1; }
  template <class T> long r(T) { return 2; }
  int (*pr)(int) = &r<int>;
  long (*qr)(int) = &r<int>;

  __attribute__((target("sse2"))) int mv();
  __attribute__((target("default"))) int mv() { return 2; }
}}.

(** The declaration has no body. Only the overload with a key has one. *)
#[local] Definition method_defined (n : name) : option bool :=
  match tu.(symbols) !! n with
  | Some (Omethod m) => Some (if m.(m_body) is Some _ then true else false)
  | _ => None
  end.

Example overloads_kept :
  map method_defined
    ["C::f(void (*)())"; "C::f(void (*)()){_ZN1C1fEPDoFvvE}";
     "C::h(int**)"; "C::h(int**){_ZN1C1hEPrPi}"]%cpp_name =
  [Some false; Some true; Some false; Some true].
Proof. vm_compute. reflexivity. Qed.

(** The signatures of the two templates differ in their return types. *)
Example instances_kept :
  let result n := match tu.(symbols) !! n with
                  | Some (Ofunction f) => Some f.(f_return)
                  | _ => None
                  end in
  map result ["template <class> r<int>($0) -> int";
              "template <class> r<int>($0) -> long"]%cpp_name = [Some Tint; Some Tlong].
Proof. vm_compute. reflexivity. Qed.

(** The types have identical definitions. Each has its own entry. *)
Example types_kept :
  forallb (fun n => if tu.(types) !! n is Some (Gstruct _) then true else false)
    ["Tag<int**>"; "Tag<int**>{_ZTS3TagIPrPiE}";
     "Tag<void (*)()>"; "Tag<void (*)()>{_ZTS3TagIPDoFvvEE}"; "Tag<int>"]%cpp_name = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Function multiversioning

The <<target>> versions of [mv()] (a Clang extension) have one mangled name.
CodeGen gives each version its own symbol, and a resolver selects a version at
run time. The parser merges the declaration of the <<sse2>> version with the
definition of the <<default>> version, so without a check [mv()] gets the body
of the <<default>> version. cpp2v adds the version attribute to the link name,
so the name has two link names and [mv()] is dropped. *)
#[local] Definition mv : name := "mv()"%cpp_name.

Example multiversion_dropped :
  tu.(symbols) !! mv = None /\ tu.(dropped_symbols) = [mv].
Proof. split; vm_compute; reflexivity. Qed.

(** Local and namespace types must differ in the operand of [typeid],
    even before the logic consults the table of types. *)
cpp.prog rtti flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
  namespace std { class type_info { public: virtual ~type_info(); }; }
  namespace f { enum L { a }; }
  namespace N {
    extern "C" const std::type_info &f() { enum L { a }; return typeid(L); }
  }
  const std::type_info &g() { return typeid(f::L); }

  template<class T> struct X {};
  using A = int __attribute__((address_space(1)));
  const std::type_info &p() { return typeid(A *); }
  const std::type_info &q() { return typeid(X<A *>); }
}}.

#[local] Definition operand (n : name) : option type :=
  match rtti.(symbols) !! n with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl (Sseq [Sdecl []; Sreturn (Some (Etypeid (inl t) _))]))
      | Some (Impl (Sseq [Sreturn (Some (Etypeid (inl t) _))])) => Some t
      | _ => None
      end
  | _ => None
  end.

Example c_local_enum :
  operand "f" = Some (Tenum "extern ""C"" f::L") /\
  operand "g()" = Some (Tenum "f::L") /\
  operand "f" <> operand "g()".
Proof. vm_compute. repeat split. discriminate. Qed.

Example address_space :
  let a := Tptr (Tunsupported "address space") in
  (match rtti.(symbols) !! "p()"%cpp_name with
   | Some (Ofunction f) => f.(f_body)
   | _ => None
   end) = Some (Impl (Sseq [Sreturn (Some (Eunsupported "lossy typeid operand"%pstring
            (Tref (Tconst (Tnamed "std::type_info")))))])) /\
  operand "q()" = Some (Tnamed (Nkeyed (Ninst "X" [Atype a]) "_ZTS1XIPU3AS1iE")).
Proof. vm_compute. repeat split. Qed.
