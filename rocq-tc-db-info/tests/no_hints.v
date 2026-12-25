Require Import tc_db_info.tc_db_info.
Require Import Ltac2.Ltac2.

Create HintDb checked discriminated.
Class C (n : nat) := MkC {}.
Class D (n : nat) := MkD {}.
Definition d : D 0 := MkD 0.
#[local] Hint Resolve d : checked.
#[local] Hint Mode C + : checked.
#[local] Hint Extern 10 => fail : checked.

Assert No Hints For C In checked.
Ltac2 Eval assert_no_hints @checked reference:(C).
Fail Assert No Hints For D In checked.
Fail Assert No Hints For C In nonexistent.

Section LocalHint.
  Variable n : nat.
  Definition c : C n := MkC n.
  #[local] Hint Resolve c : checked.
  Fail Ltac2 Eval assert_no_hints @checked reference:(C).
  Fail Assert No Hints For C In checked.
End LocalHint.

Assert No Hints For C In checked.
#[local] Hint Extern 0 (C _) => fail : checked.
Fail Assert No Hints For C In checked.
