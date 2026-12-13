import Mathlib.Tactic

namespace PellNormForms

/-- Théorème 1 (Verrou déterministe modulo 24) :
si $p \equiv \pm 1 \pmod{8}$ et $p \equiv \pm 1 \pmod{12}$, alors
$p \equiv \pm 1 \pmod{24}$ et la classe $p \equiv 23 \pmod{24}$
équivaut à $v_2(p-1)=1$ et à $v_3(p-1)=0$. -/
theorem mod_24_lock (p : ℕ)
    (h8 : p % 8 = 1 ∨ p % 8 = 7)
    (h12 : p % 12 = 1 ∨ p % 12 = 11) :
    (p % 24 = 1 ∨ p % 24 = 23) ∧
    (p % 24 = 23 ↔ (p - 1) % 2 = 0 ∧ (p - 1) % 4 ≠ 0) ∧
    (p % 24 = 23 ↔ (p - 1) % 3 ≠ 0) := by
  omega

/-- Corollaire 1 : Identité rationnelle exacte pour $\kappa_O = 424/391$. -/
theorem kappa_O_exact :
    let u : ℚ := 2 * (17 / 28 - 1 / 2)
    let w : ℚ := 2 * (23 / 26 - 1 / 2)
    let p_joint : ℚ := (1 / 2) * (1 + u * w)
    p_joint / ((17 / 28) * (23 / 26)) = 424 / 391 := by
  norm_num

/-- Corollaire 2 : Identité rationnelle exacte pour $\kappa_\cap = 178/159$. -/
theorem kappa_inter_exact :
    let j1 : ℚ := 2 * (21 / 40 - 1 / 2)
    let j3 : ℚ := 2 * (53 / 60 - 1 / 2)
    let p_joint : ℚ := (1 / 2) * (1 + j1 * j3)
    p_joint / ((21 / 40) * (53 / 60)) = 178 / 159 := by
  norm_num

/-- Lemme 3 : Partition exacte de $\lambda_5 = 119/124$. -/
theorem partition_lambda_5 :
    (1 / 2 : ℚ) * 1 + (1 / 2 : ℚ) * (57 / 62) = 119 / 124 := by
  norm_num

end PellNormForms
