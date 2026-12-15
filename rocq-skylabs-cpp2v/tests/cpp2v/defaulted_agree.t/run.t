cpp2v prints [Defaulted] for a defaulted copy or move constructor of a
struct that the program does not use, if BRiCk computes the initializer list
that clang made ([defaulted_copy.inits] in <<translation_unit.v>>). With
<<--keep-checked-bodies>>, cpp2v prints the body of clang. This test compares
the two outputs (see <<agree.v>>).

  $ translate() {
  >   cpp2v_command -o "$2.v" "$1.cpp" $3 -- -std=c++23 ${4:-} 2> /dev/null
  >   rocq c -w -notation-overridden -w -notation-incompatible-prefix "$2.v"
  > }
  $ rocq c agree.v

A program that uses no constructor: cpp2v prints [Defaulted] exactly for
the constructors with the initializer list that BRiCk computes.

  $ translate cases cases_elab "--elaborate"
  $ translate cases cases_elab_bodies "--elaborate --keep-checked-bodies"
  $ translate cases cases_noelab "--no-elaborate"
  $ translate cases cases_noelab_bodies "--no-elaborate --keep-checked-bodies"
  $ rocq c cases_check.v
       = ["more::VB::VB(more::VB&&)"%cpp_name;
          "more::TP::TP(more::TP&&)"%cpp_name;
          "more::SC::SC(more::SC&&)"%cpp_name;
          "more::SA::SA(more::SA&&)"%cpp_name;
          "more::PKB::PKB(more::PKB&&)"%cpp_name;
          "more::HVD::HVD(more::HVD&&)"%cpp_name;
          "more::HB::HB(more::HB&&)"%cpp_name; "X::X(X&&)"%cpp_name;
          "W::W(W&&)"%cpp_name; "V::V(V&&)"%cpp_name; "NU::NU(NU&&)"%cpp_name;
          "NP::NP(NP&&)"%cpp_name; "MU::MU(MU&&)"%cpp_name;
          "M::M(M&&)"%cpp_name; "B::B(B&&)"%cpp_name; "AU::AU(AU&&)"%cpp_name;
          "SE<char>::SE(SE<char>&&)"%cpp_name;
          "A3<int>::A3(A3<int>&&)"%cpp_name;
          "more::VB::VB(const more::VB&)"%cpp_name;
          "more::TP::TP(const more::TP&)"%cpp_name;
          "more::SC::SC(const more::SC&)"%cpp_name;
          "more::SA::SA(const more::SA&)"%cpp_name;
          "more::PKB::PKB(const more::PKB&)"%cpp_name;
          "more::HVD::HVD(const more::HVD&)"%cpp_name;
          "more::HB::HB(const more::HB&)"%cpp_name;
          "more::AL::AL(const more::AL&)"%cpp_name;
          "XE::XE(const XE&)"%cpp_name; "XC3::XC3(const XC3&)"%cpp_name;
          "X2::X2(const X2&)"%cpp_name; "X::X(const X&)"%cpp_name;
          "W::W(const W&)"%cpp_name; "V::V(const V&)"%cpp_name;
          "NU::NU(const NU&)"%cpp_name; "NP::NP(const NP&)"%cpp_name;
          "MC::MC(const MC&)"%cpp_name; "M::M(const M&)"%cpp_name;
          "HQ::HQ(const HQ&)"%cpp_name; "EX::EX(const EX&)"%cpp_name;
          "CO::CO(const CO&)"%cpp_name; "CM::CM(const CM&)"%cpp_name;
          "B::B(const B&)"%cpp_name; "AU::AU(const AU&)"%cpp_name;
          "SE<char>::SE(const SE<char>&)"%cpp_name;
          "DQ<int>::DQ(const DQ<int>&)"%cpp_name;
          "A3<int>::A3(const A3<int>&)"%cpp_name; "T::T(T&)"%cpp_name;
          "N::N(N&)"%cpp_name]
       : list name
       = ["more::RR::RR(more::RR&&)"%cpp_name;
          "more::PK::PK(more::PK&&)"%cpp_name;
          "more::OA::OA(more::OA&&)"%cpp_name;
          "more::MA::MA(more::MA&&)"%cpp_name;
          "more::HAP::HAP(more::HAP&&)"%cpp_name;
          "more::CX::CX(more::CX&&)"%cpp_name;
          "more::BI::BI(more::BI&&)"%cpp_name;
          "more::AL::AL(more::AL&&)"%cpp_name; "YC::YC(YC&&)"%cpp_name;
          "XE::XE(XE&&)"%cpp_name; "XC3::XC3(XC3&&)"%cpp_name;
          "XC::XC(XC&&)"%cpp_name; "X2::X2(X2&&)"%cpp_name;
          "MC::MC(MC&&)"%cpp_name; "LD::LD(LD&&)"%cpp_name;
          "HQ::HQ(HQ&&)"%cpp_name; "CM::CM(CM&&)"%cpp_name;
          "A::A(A&&)"%cpp_name;
          ("more::AP"
           .:: Nctor
                 [Tref
                    (Tconst
                       (Tattributed
                          [attr.Other "MayAlias" "__attribute__((may_alias))"]
                          "more::AP"))])%cpp_field;
          "more::PK::PK(const more::PK&)"%cpp_name;
          "more::OA::OA(const more::OA&)"%cpp_name;
          "more::MA::MA(const more::MA&)"%cpp_name;
          "more::HAP::HAP(const more::HAP&)"%cpp_name;
          "more::CX::CX(const more::CX&)"%cpp_name;
          "more::BI::BI(const more::BI&)"%cpp_name;
          "YC::YC(const YC&)"%cpp_name; "XC::XC(const XC&)"%cpp_name;
          "VM::VM(const VM&)"%cpp_name; "MU::MU(const MU&)"%cpp_name;
          "LD::LD(const LD&)"%cpp_name; "A::A(const A&)"%cpp_name;
          "KX::KX(KX&)"%cpp_name]
       : list name
       = ["more::VB::VB(more::VB&&)"%cpp_name; "X::X(X&&)"%cpp_name;
          "V::V(V&&)"%cpp_name; "M::M(M&&)"%cpp_name; "B::B(B&&)"%cpp_name;
          "more::VB::VB(const more::VB&)"%cpp_name;
          "XC3::XC3(const XC3&)"%cpp_name; "X2::X2(const X2&)"%cpp_name;
          "X::X(const X&)"%cpp_name; "V::V(const V&)"%cpp_name;
          "M::M(const M&)"%cpp_name; "HQ::HQ(const HQ&)"%cpp_name;
          "B::B(const B&)"%cpp_name]
       : list name
       = ["YC::YC(YC&&)"%cpp_name; "XC3::XC3(XC3&&)"%cpp_name;
          "XC::XC(XC&&)"%cpp_name; "X2::X2(X2&&)"%cpp_name;
          "HQ::HQ(HQ&&)"%cpp_name; "YC::YC(const YC&)"%cpp_name;
          "XC::XC(const XC&)"%cpp_name; "VM::VM(const VM&)"%cpp_name;
          "KX::KX(KX&)"%cpp_name]
       : list name
       = ["more::RR::RR(more::RR&&)"%cpp_name;
          "more::PK::PK(more::PK&&)"%cpp_name;
          "more::OA::OA(more::OA&&)"%cpp_name;
          "more::MA::MA(more::MA&&)"%cpp_name;
          "more::HAP::HAP(more::HAP&&)"%cpp_name;
          "more::CX::CX(more::CX&&)"%cpp_name;
          "more::BI::BI(more::BI&&)"%cpp_name;
          "more::AL::AL(more::AL&&)"%cpp_name; "XE::XE(XE&&)"%cpp_name;
          "MC::MC(MC&&)"%cpp_name; "LD::LD(LD&&)"%cpp_name;
          "CM::CM(CM&&)"%cpp_name; "A::A(A&&)"%cpp_name;
          ("more::AP"
           .:: Nctor
                 [Tref
                    (Tconst
                       (Tattributed
                          [attr.Other "MayAlias" "__attribute__((may_alias))"]
                          "more::AP"))])%cpp_field;
          "more::PK::PK(const more::PK&)"%cpp_name;
          "more::OA::OA(const more::OA&)"%cpp_name;
          "more::MA::MA(const more::MA&)"%cpp_name;
          "more::HAP::HAP(const more::HAP&)"%cpp_name;
          "more::CX::CX(const more::CX&)"%cpp_name;
          "more::BI::BI(const more::BI&)"%cpp_name;
          "MU::MU(const MU&)"%cpp_name; "LD::LD(const LD&)"%cpp_name;
          "A::A(const A&)"%cpp_name]
       : list name

A class with a member of an implicit class. cpp2v does not print the
constructors of the implicit class, so BRiCk cannot compute the list.

  $ translate va va_elab "--elaborate" "--target=aarch64-linux-gnu"
  $ translate va va_elab_bodies "--elaborate --keep-checked-bodies" "--target=aarch64-linux-gnu"
  $ rocq c va_check.v
       = ["VA::VA(VA&&)"%cpp_name; "VA::VA(const VA&)"%cpp_name]
       : list name

Headers of the C++ standard library.

  $ translate std std_elab "--elaborate"
  $ translate std std_elab_bodies "--elaborate --keep-checked-bodies"
  $ rocq c std_check.v
