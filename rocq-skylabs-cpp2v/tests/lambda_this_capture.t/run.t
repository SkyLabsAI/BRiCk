The field of a closure that holds the capture of this or of *this has the
name that the body of the lambda reads, so the types check.
  $ cpp2v -check-types -o test.v test.cpp -- -std=c++17 2>cpp2v.log
The printer breaks lines between any two tokens.
  $ tr -s ' \n' ' ' < test.v > flat.v
  $ grep -c 'field_name.CaptureVar "this"' flat.v
  0
  [1]
One field for each of the 8 closure classes.
  $ grep -o 'mkMember field_name.CaptureThis' flat.v | wc -l | sed -e 's/ //g'
  8
A capture of this is read as a pointer: by_pointer, by_default_reference,
and the inner lambda of nested.
  $ grep -o 'Ecapture_this Q[CM]' flat.v | sort | uniq -c | sed -e 's/^ *//'
  3 Ecapture_this QC
A by-copy capture of *this gives the address of the field. The mutable lambda
reads it twice, the outer lambda of nested once for the capture of its inner
lambda, and the generic lambda once in its template and once in its
instance.
  $ grep -o 'Eaddrof (Ecapture Q[CM] field_name.CaptureThis' flat.v | sort | uniq -c | sed -e 's/^ *//'
  5 Eaddrof (Ecapture QC field_name.CaptureThis
  2 Eaddrof (Ecapture QM field_name.CaptureThis
  $ rocq c -w -notation-overridden -w -notation-incompatible-prefix test.v
