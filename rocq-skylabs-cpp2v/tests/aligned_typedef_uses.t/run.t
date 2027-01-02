A typedef with an aligned attribute is an extension. GCC and Clang do not agree on
its effect in many uses, and cpp2v takes the alignments, the class layouts and the
values of constant expressions from Clang. So cpp2v supports only the uses that occur
in practice: a pointer to a typedef that lowers the alignment of a scalar type, a
member of such a type, and a typedef that repeats the natural alignment. (cpp2v does
not support vector types.)

  $ check_cpp2v supported.cpp
  cpp2v -v -check-types -o supported_17_cpp.v supported.cpp -- -std=c++17 2>&1 | sed 's/^ *[0-9]* | //'
  rocq c -w -notation-overridden -w -notation-incompatible-prefix supported_17_cpp.v
  $ grep unsupported supported_17_cpp.v | grep -c -v Vector
  0
  [1]

cpp2v stops with an error at each other use, and writes no output.

  $ cpp2v -o refused.v refused.cpp -- -std=c++20 -w 2>&1 | sed -E 's/^.*(refused.cpp:[0-9]+):[0-9]+: error: [^:]*: /\1: /'
  refused.cpp:14: a compiler ignores it
  refused.cpp:15: on an alias template
  refused.cpp:16: a compiler ignores it
  refused.cpp:17: a compiler ignores it
  refused.cpp:18: a compiler ignores it
  refused.cpp:19: on an enumeration
  refused.cpp:21: a compiler ignores it
  refused.cpp:23: on an explicit instantiation
  refused.cpp:26: inside a declarator
  refused.cpp:27: inside a declarator
  refused.cpp:30: several alignments of a class
  refused.cpp:31: several alignments of a typedef
  refused.cpp:32: several alignments of a class
  refused.cpp:35: declarations of a typedef with different alignments
  refused.cpp:37: declarations of a typedef with different alignments
  refused.cpp:39: declarations of a typedef with different alignments
  refused.cpp:41: declarations with different alignments in the type
  refused.cpp:43: declarations with different alignments in the type
  refused.cpp:45: declarations with different alignments in the type
  refused.cpp:48: use of a typedef
  refused.cpp:49: use of a typedef
  refused.cpp:50: use of a typedef
  refused.cpp:51: use of a typedef
  refused.cpp:52: use of a typedef
  refused.cpp:52: use of a typedef
  refused.cpp:53: use of a typedef
  refused.cpp:53: use of a typedef
  refused.cpp:54: use of a typedef
  refused.cpp:55: use of a typedef
  refused.cpp:56: use of a typedef
  refused.cpp:57: use of a typedef
  refused.cpp:58: use of a typedef
  refused.cpp:58: use of a typedef
  refused.cpp:59: use of a typedef
  refused.cpp:60: use of a typedef
  refused.cpp:60: use of a typedef
  refused.cpp:61: use of a typedef
  refused.cpp:62: use of a typedef
  refused.cpp:63: on a bit-field
  refused.cpp:64: use of a typedef
  refused.cpp:65: use of a typedef
  refused.cpp:67: use of a typedef
  refused.cpp:70: use of a typedef
  refused.cpp:72: use of a typedef
  refused.cpp:73: use of a typedef
  refused.cpp:74: use of a typedef
  refused.cpp:75: use of a typedef
  refused.cpp:75: use of a typedef
  refused.cpp:77: use of a typedef
  refused.cpp:78: use of a typedef
  refused.cpp:79: use of a typedef
  refused.cpp:80: use of a typedef
  refused.cpp:81: use of a typedef
  refused.cpp:81: use of a typedef
  refused.cpp:82: use of a typedef
  refused.cpp:84: alignof an expression with the attribute
  refused.cpp:86: alignof an expression with the attribute
  refused.cpp:90: comparison of layouts
  refused.cpp:90: comparison of layouts
  refused.cpp:91: atomic operation with such a typedef
  refused.cpp:92: use of a typedef
  refused.cpp:94: structured binding of an array that uses such a typedef
  refused.cpp:95: use of a typedef
  refused.cpp:95: use of a typedef
  refused.cpp:98: use of a typedef
  refused.cpp:99: use of a typedef
  refused.cpp:100: use of a typedef
  refused.cpp:101: typedef as a template argument
  refused.cpp:101: use of a typedef
  refused.cpp:102: typedef as a template argument
  refused.cpp:103: test of an alignment in a concept or in the signature of a template, and I1 has an attribute
  refused.cpp:104: typedef as a template argument
  refused.cpp:105: test of an alignment in a concept or in the signature of a template, and I1 has an attribute
  refused.cpp:106: test of an alignment in a concept or in the signature of a template, and I1 has an attribute
  refused.cpp:108: test of an alignment in a concept or in the signature of a template, and I1 has an attribute
  refused.cpp:110: use of a typedef
  refused.cpp:112: typedef in a template argument
  refused.cpp:113: typeof an expression with such a typedef
  refused.cpp:113: use of a typedef
  refused.cpp:114: decltype of an expression with such a typedef
  refused.cpp:114: use of a typedef
  refused.cpp:116: typedef as a template argument
  refused.cpp:119: use of a typedef
  refused.cpp:119: use of a typedef
  cpp2v supports a typedef that lowers the alignment of a scalar type only as the target of a pointer and as the type of a member. See <<AlignedAttrs.hpp>>.
  [1]
  $ test -e refused.v
  [1]
