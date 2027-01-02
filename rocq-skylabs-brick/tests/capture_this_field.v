Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** A lambda capturing [this] stores the captured pointer in an anonymous field
    named [field_name.CaptureThis] ([Nid ".this"]), matching [Ecapture_this]. *)
cpp.prog source flags "-std=c++17" prog cpp:{{
  struct S {
    int x;
    int f(int y) {
      auto explicit_this = [this, y]() { return x + y; };
      auto implicit_ref = [&]() { return x; };
      auto implicit_val = [=]() { return x; };
      auto copied = explicit_this;
      return explicit_this() + implicit_ref() + implicit_val() + copied();
    }
    int g() const {
      auto explicit_this = [this]() { return x; };
      return explicit_this();
    }
  };
}}.

Definition field_names (cls : name) : list field_name :=
  match source.(types) !! cls with
  | Some (Gstruct s) => mem_name <$> s.(s_fields)
  | _ => []
  end.

Goal field_names "S::f(int)::@0" = [field_name.CaptureThis; Nid "y"].
Proof. by vm_compute. Qed.

Goal field_names "S::f(int)::@1" = [field_name.CaptureThis].
Proof. by vm_compute. Qed.

Goal field_names "S::f(int)::@2" = [field_name.CaptureThis].
Proof. by vm_compute. Qed.

Goal field_names "S::g() const::@0" = [field_name.CaptureThis].
Proof. by vm_compute. Qed.

(** The compiler-provided copy constructor of a closure capturing [this]
    initializes and reads [field_name.CaptureThis]. *)
Definition copy_ctor_init_fields (cls : name) : option (list field_name) :=
  match source.(symbols) !! Nfunction (Nscoped cls Nctor) (signature.plain [Tref (Tconst (Tnamed cls))]) with
  | Some (Oconstructor c) =>
      match c.(c_body) with
      | Some (CompilerProvided (inits, _)) =>
          Some (flat_map (fun i =>
            match i.(init_path) with
            | InitField f => [f]
            | _ => []
            end) inits)
      | _ => None
      end
  | _ => None
  end.

Goal copy_ctor_init_fields "S::f(int)::@0" = Some [field_name.CaptureThis; Nid "y"].
Proof. by vm_compute. Qed.

(** Field lookup in [decltype.check_tu] succeeds for [Ecapture_this] and the
    closure's copy constructor. *)
Goal decltype.check_tu source = trace.Success tt.
Proof. by vm_compute. Qed.
