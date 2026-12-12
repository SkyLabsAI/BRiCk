Q = @
# A small template depth, so that the instantiation of [Box<int>::rec] fails
# soon.
FLAGS = -ftemplate-depth=32

all: inc_hpp.v src_cpp.v inc_20_hpp.v src_20_cpp.v spec_hpp.v spec_cpp.v

%_20_cpp.v: %.cpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++20 $(FLAGS)
%_20_hpp.v: %.hpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++20 $(FLAGS)
%_cpp.v: %.cpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++17 $(FLAGS)
%_hpp.v: %.hpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++17 $(FLAGS)
