import LeanVerify.Transitions
namespace LeanVerify
def kyber_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= kyber_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
