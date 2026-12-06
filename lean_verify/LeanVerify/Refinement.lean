import LeanVerify.Correctness
namespace LeanVerify
def stakeagg_runInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (stakeagg_runMint stakeagg_runInit 2 (2 * stakeagg_runUnitCostWei)).isSome = true := by decide
example : stakeagg_runMint { stakeagg_runInit with locked := 2 } 1 stakeagg_runUnitCostWei = none := by decide
example : stakeagg_runAcceptOwner stakeagg_runInit 0 = none := by decide
end LeanVerify
