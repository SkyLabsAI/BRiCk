Q = @

all: inc_hpp.v src_cpp.v inc_14_hpp.v src_14_cpp.v inc_20_hpp.v src_20_cpp.v

%_20_cpp.v: %.cpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++20
%_20_hpp.v: %.hpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++20
%_14_cpp.v: %.cpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++14
%_14_hpp.v: %.hpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++14
%_cpp.v: %.cpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++17
%_hpp.v: %.hpp
	$(Q)cpp2v -v -o $@ $< -- -std=c++17
