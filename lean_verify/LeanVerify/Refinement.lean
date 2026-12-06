import LeanVerify.Correctness
namespace LeanVerify
def kyber_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (kyber_kitMint kyber_kitInit 2 (2 * kyber_kitUnitCostWei)).isSome = true := by decide
example : kyber_kitMint { kyber_kitInit with locked := 2 } 1 kyber_kitUnitCostWei = none := by decide
example : kyber_kitAcceptOwner kyber_kitInit 0 = none := by decide
end LeanVerify
