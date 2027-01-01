Generating test files.

  $ ocaml gen.ml 1    > small.v
  $ ocaml gen.ml 7    > medium.v
  $ ocaml gen.ml 200  > large.v
  $ ocaml gen.ml 1000 > huge.v
  $ wc -l *.v
       5 err_out.v
    9976 huge.v
    1976 large.v
      46 medium.v
      46 medium_variation.v
       7 small.v
   12056 total

Running rocq

  $ rocq compile -color on small.v
  $ rocq compile -color on medium.v
  $ rocq compile -color on large.v
  $ rocq compile -color on huge.v
  $ rocq compile -color on medium_variation.v
  $ rocq compile -color on -package rocq-core.ltac2 err_out.v 2>&1
  File "./err_out.v", line 3, characters 6-20:
  Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
  nat : Set
  
  nat is not universe polymorphic
  Expands to: Inductive Corelib.Init.Datatypes.nat
  Declared in library Corelib.Init.Datatypes, line 185, characters 10-13
  $ rm *.vo *.glob

Running our rocq wrapper

  $ rocq-perf "$(command -v rocq)" compile -color on small.v
  $ rocq-perf "$(command -v rocq)" compile -color on medium.v
  $ rocq-perf "$(command -v rocq)" compile -color on large.v
  $ rocq-perf "$(command -v rocq)" compile -color on huge.v
  $ rocq-perf "$(command -v rocq)" compile -color on medium_variation.v
  $ rocq-perf "$(command -v rocq)" compile -color on -package rocq-core.ltac2 err_out.v > out.txt 2> err.txt
  $ cat out.txt
  nat : Set
  
  nat is not universe polymorphic
  Expands to: Inductive Corelib.Init.Datatypes.nat
  Declared in library Corelib.Init.Datatypes, line 185, characters 10-13
  $ cat err.txt
  File "./err_out.v", line 3, characters 6-20:
  Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]

Extracting all the data

  $ globfs extract small.glob
  $ globfs extract medium.glob
  $ globfs extract large.glob
  $ globfs extract huge.glob
  $ globfs extract medium_variation.glob
  $ globfs extract err_out.glob
  $ ls *.v* *.glob*
  err_out.glob
  err_out.glob.gc.csvline
  err_out.glob.perf.csvline
  err_out.glob.perf.json
  err_out.glob.stderr
  err_out.glob.stdout
  err_out.v
  err_out.vo
  huge.glob
  huge.glob.gc.csvline
  huge.glob.perf.csvline
  huge.glob.perf.json
  huge.v
  huge.vo
  large.glob
  large.glob.gc.csvline
  large.glob.perf.csvline
  large.glob.perf.json
  large.v
  large.vo
  medium.glob
  medium.glob.gc.csvline
  medium.glob.perf.csvline
  medium.glob.perf.json
  medium.v
  medium.vo
  medium_variation.glob
  medium_variation.glob.gc.csvline
  medium_variation.glob.perf.csvline
  medium_variation.glob.perf.json
  medium_variation.v
  medium_variation.vo
  small.glob
  small.glob.gc.csvline
  small.glob.perf.csvline
  small.glob.perf.json
  small.v
  small.vo

Build CSV summary

  $ rocq-perf.csv-summary > summary.csv
  $ wc -l summary.csv
  7 summary.csv

Adding noise

  $ rocq-perf.add-noise 0.05 small.glob.perf.json small.glob.perf.json.5p
  $ rocq-perf.add-noise 0.05 medium.glob.perf.json medium.glob.perf.json.5p
  $ rocq-perf.add-noise 0.05 large.glob.perf.json large.glob.perf.json.5p
  $ rocq-perf.add-noise 0.05 huge.glob.perf.json huge.glob.perf.json.5p
  $ rocq-perf.add-noise 0.05 medium_variation.glob.perf.json medium_variation.glob.perf.json.5p

Test webpage

  $ rocq-perf.html-diff small.v small.glob.perf.json small.v small.glob.perf.json.5p > small.html
  $ rocq-perf.html-diff medium.v medium.glob.perf.json medium.v medium.glob.perf.json.5p > medium.html
  $ rocq-perf.html-diff large.v large.glob.perf.json large.v large.glob.perf.json.5p > large.html
  $ rocq-perf.html-diff huge.v huge.glob.perf.json huge.v huge.glob.perf.json.5p > huge.html

  $ rocq-perf.html-diff small.v small.glob.perf.json medium.v medium.glob.perf.json.5p > medium_small_ref.html
  $ rocq-perf.html-diff medium.v medium.glob.perf.json small.v small.glob.perf.json.5p > medium_small_src.html

  $ rocq-perf.html-diff medium.v medium.glob.perf.json medium_variation.v medium_variation.glob.perf.json.5p > medium_medium_variation.html
