import LeanVerify.Transitions
namespace LeanVerify
def stakeagg_runSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= stakeagg_runMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
