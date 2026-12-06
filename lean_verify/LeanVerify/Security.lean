import LeanVerify.Invariants
namespace LeanVerify
theorem stakeagg_run_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : stakeagg_runMint st amt val = none := by
  simp [stakeagg_runMint, hLock]

theorem stakeagg_run_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * stakeagg_runUnitCostWei) : stakeagg_runMint st amt val = none := by
  unfold stakeagg_runMint
  simp [Nat.not_le_of_lt hUnder]

theorem stakeagg_run_zero_owner_rejected (st : ContractState) :
    stakeagg_runAcceptOwner st 0 = none := by
  simp [stakeagg_runAcceptOwner]
end LeanVerify
