import LeanVerify.Invariants
namespace LeanVerify
theorem kyber_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : kyber_kitMint st amt val = none := by
  simp [kyber_kitMint, hLock]

theorem kyber_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * kyber_kitUnitCostWei) : kyber_kitMint st amt val = none := by
  unfold kyber_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem kyber_kit_zero_owner_rejected (st : ContractState) :
    kyber_kitAcceptOwner st 0 = none := by
  simp [kyber_kitAcceptOwner]
end LeanVerify
