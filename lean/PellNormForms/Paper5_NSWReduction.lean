import PellNormForms.Core

namespace PellNormForms

/-- Réduction algébrique exacte vers la suite NSW ($S_m = H_{2m-1}$) :
$2 D_{2m+1} = H_{2m+1}^2 - 3$. -/
theorem nsw_reduction_exact (m : ℕ) :
    2 * D (2 * m + 1) = (H (2 * m + 1)) ^ 2 - 3 := by
  unfold D
  have h := pell_fundamental_identity (2 * m + 1)
  have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  linarith

end PellNormForms
