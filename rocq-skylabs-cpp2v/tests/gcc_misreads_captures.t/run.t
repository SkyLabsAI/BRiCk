GCC 14 and 15 read the captures of some lambdas with an explicit object parameter
from a wrong address (SkyLabsAI/BRiCk#861). cpp2v marks the call operators of these
lambdas, and the logic refuses them. The body stays in the AST, so that the
machine can run it.

  $ cpp2v_command -check-types -o test_cpp.v test.cpp -- -std=c++23 -Wno-unused-lambda-capture 2>cpp2v.log
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test test_cpp.v
  $ rocq c $CHECK_CPP2V_ROCQC_ARGS -Q . test check.v
       = ["bad_derived(int)"%cpp_name; "bad_template(int)"%cpp_name;
          "bad_const(int)"%cpp_name; "bad_copy(int)"%cpp_name;
          "bad_dtor(int)"%cpp_name; "bad_init(int)"%cpp_name;
          "bad_mixed(int)"%cpp_name; "bad_move(int)"%cpp_name;
          "bad_nested(int)"%cpp_name; "bad_ref(int)"%cpp_name;
          "bad_unnamed(int)"%cpp_name; "wide_no_read(int)"%cpp_name]
       : list name

A capture of a copy of the object counts too. There is no type check, because it
fails with Clang 21: see [star_this.cpp].
  $ cpp2v_command -o star_this_cpp.v star_this.cpp -- -std=c++23
  $ grep -c 'attr.Gcc_misreads_captures' star_this_cpp.v
  1
