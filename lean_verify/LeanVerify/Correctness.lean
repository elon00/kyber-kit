import LeanVerify.Security
namespace LeanVerify
theorem kyber_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : kyber_kitMint st amt val = some st') :
    st'.totalSupply <= kyber_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold kyber_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem kyber_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : kyber_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold kyber_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
