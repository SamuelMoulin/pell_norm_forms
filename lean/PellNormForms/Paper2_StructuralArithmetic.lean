import PellNormForms.Core

namespace PellNormForms

/-- Couplage affine de Pell : $E_k = 2 D_k + (-1)^k + 2$. -/
theorem pell_affine_coupling (k : ℕ) :
    E k = 2 * D k + (-1 : ℤ) ^ k + 2 := by
  unfold E D
  have h := pell_fundamental_identity k
  linarith

/-- Identité de Cassini pour $H_k$ : $H_{k+1}^2 - H_k H_{k+2} = 2 (-1)^{k+1}$. -/
theorem cassini_H (k : ℕ) :
    H (k + 1) ^ 2 - H k * H (k + 2) = 2 * (-1 : ℤ) ^ (k + 1) := by
  have h1 := pell_fundamental_identity k
  obtain ⟨hP1, hH1⟩ := PH_step k
  obtain ⟨hP2, hH2⟩ := PH_step (k + 1)
  rw [hH2, hH1, hP1, pow_succ]
  linear_combination -2 * h1

/-- Pliage de Cassini : pour $k$ pair ($k = 2m + 2$), $E_{2m+2} = H_{2m+1} H_{2m+3}$. -/
theorem cassini_folding_even (m : ℕ) :
    E (2 * m + 2) = H (2 * m + 1) * H (2 * m + 3) := by
  unfold E
  have h := cassini_H (2 * m + 1)
  have hpow : (-1 : ℤ) ^ (2 * m + 2) = 1 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]
    norm_num
  linarith

/-- Identité de certification $N + 1$ : $E_{2m+1} + 1 = 2 P_{2m} P_{2m+2}$. -/
theorem certification_E_odd (m : ℕ) :
    E (2 * m + 1) + 1 = 2 * P (2 * m) * P (2 * m + 2) := by
  unfold E
  have h1 := pell_fundamental_identity (2 * m)
  obtain ⟨hP1, hH1⟩ := PH_step (2 * m)
  obtain ⟨hP2, _⟩ := PH_step (2 * m + 1)
  have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hpow] at h1
  rw [hP2, hH1, hP1]
  linear_combination h1

lemma H_mod_5_step (k : ℕ) :
    H (k + 12) % 5 = H k % 5 ∧ H (k + 13) % 5 = H (k + 1) % 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [H]
    omega

lemma H_mod_5_periodic (k : ℕ) : H k % 5 = H (k % 12) % 5 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 12
    · rw [Nat.mod_eq_of_lt hk]
    · have h1 : k = (k - 12) + 12 := by omega
      have h2 : (k - 12) % 12 = k % 12 := by omega
      rw [h1, (H_mod_5_step (k - 12)).1, ih (k - 12) (by omega), h2, ← h1]

lemma H_mod_7_step (k : ℕ) :
    H (k + 6) % 7 = H k % 7 ∧ H (k + 7) % 7 = H (k + 1) % 7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [H]
    omega

lemma H_mod_7_periodic (k : ℕ) : H k % 7 = H (k % 6) % 7 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 6
    · rw [Nat.mod_eq_of_lt hk]
    · have h1 : k = (k - 6) + 6 := by omega
      have h2 : (k - 6) % 6 = k % 6 := by omega
      rw [h1, (H_mod_7_step (k - 6)).1, ih (k - 6) (by omega), h2, ← h1]

/-- Système couvrant : pour tout $k$, $5 \mid (H_k^2 + 6)$ ou $7 \mid (H_k^2 + 6)$. -/
theorem covering_system_H_sq_plus_6 (k : ℕ) :
    (5 : ℤ) ∣ (H k ^ 2 + 6) ∨ (7 : ℤ) ∣ (H k ^ 2 + 6) := by
  have h5 := H_mod_5_periodic k
  have h7 := H_mod_7_periodic k
  have hsq5 : H k ^ 2 % 5 = H (k % 12) ^ 2 % 5 := by
    rw [sq, sq, Int.mul_emod, h5, ← Int.mul_emod]
  have hsq7 : H k ^ 2 % 7 = H (k % 6) ^ 2 % 7 := by
    rw [sq, sq, Int.mul_emod, h7, ← Int.mul_emod]
  have hlt : k % 12 < 12 := Nat.mod_lt k (by decide)
  have h6 : k % 6 = (k % 12) % 6 := by omega
  rw [h6] at hsq7
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  interval_cases h : k % 12 <;> simp [H] at hsq5 hsq7 <;> omega

end PellNormForms
