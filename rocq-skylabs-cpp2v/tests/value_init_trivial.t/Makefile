CPPFLAGS = -std=c++20

Q = @

all: test_cpp.v

%_cpp.v: %.cpp
	$(Q)cpp2v -v -o $@ $< --check-types -- $(CPPFLAGS)
