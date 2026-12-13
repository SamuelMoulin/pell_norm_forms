import PellNormForms.Core

namespace PellNormForms

/-- Périodicité modulo 8 de la suite de Pell. -/
lemma P_mod_8_step (k : ℕ) :
    P (k + 8) % 8 = P k % 8 ∧ P (k + 9) % 8 = P (k + 1) % 8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [P]
    omega

lemma P_mod_8_periodic (k : ℕ) : P k % 8 = P (k % 8) % 8 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 8
    · rw [Nat.mod_eq_of_lt hk]
    · have h1 : k = (k - 8) + 8 := by omega
      have h2 : (k - 8) % 8 = k % 8 := by omega
      rw [h1, (P_mod_8_step (k - 8)).1, ih (k - 8) (by omega), h2, ← h1]

/-- Théorème 1 (i) : $D_k$ est pair si et seulement si $k$ est pair. -/
theorem D_even_iff (k : ℕ) : Even (D k) ↔ Even k := by
  have hP := P_mod_8_periodic k
  have hP2 : P k % 2 = P (k % 8) % 2 := by omega
  have hsq : P k ^ 2 % 2 = P (k % 8) ^ 2 % 2 := by
    rw [sq, sq, Int.mul_emod, hP2, ← Int.mul_emod]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  rw [Int.even_iff, Nat.even_iff]
  unfold D
  have hmod : (P k ^ 2 - 2) % 2 = (P (k % 8) ^ 2 - 2) % 2 := by omega
  rw [hmod]
  interval_cases h : k % 8 <;> simp [P] <;> omega

/-- Théorème 1 (ii) : Pour tout $k$ impair, $D_k \equiv 7 \pmod 8$. -/
theorem D_mod_8_of_odd (k : ℕ) (hk : Odd k) : D k % 8 = 7 := by
  have hP := P_mod_8_periodic k
  have hsq : P k ^ 2 % 8 = P (k % 8) ^ 2 % 8 := by
    rw [sq, sq, Int.mul_emod, hP, ← Int.mul_emod]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hodd : k % 2 = 1 := Nat.odd_iff.mp hk
  unfold D
  have hmod : (P k ^ 2 - 2) % 8 = (P (k % 8) ^ 2 - 2) % 8 := by omega
  rw [hmod]
  interval_cases h : k % 8 <;> simp [P] at * <;> omega

/-- Proposition 1 (i) : Si $p \mid D_k$, alors $2$ est un carré modulo $p$. -/
theorem prop1_quadratic_residue (k p : ℕ) (hdvd : (p : ℤ) ∣ D k) :
    IsSquare (2 : ZMod p) := by
  unfold D at hdvd
  have h0 : ((P k ^ 2 - 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at h0
  refine ⟨(P k : ZMod p), ?_⟩
  rw [← sq]
  exact (sub_eq_zero.mp h0).symm

/-- Périodicité modulo 7 de la suite de Pell (période 6). -/
lemma P_mod_7_step (k : ℕ) :
    P (k + 6) % 7 = P k % 7 ∧ P (k + 7) % 7 = P (k + 1) % 7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [P]
    omega

lemma P_mod_7_periodic (k : ℕ) : P k % 7 = P (k % 6) % 7 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 6
    · rw [Nat.mod_eq_of_lt hk]
    · have h1 : k = (k - 6) + 6 := by omega
      have h2 : (k - 6) % 6 = k % 6 := by omega
      rw [h1, (P_mod_7_step (k - 6)).1, ih (k - 6) (by omega), h2, ← h1]

/-- Proposition 1 (ii) : $7 \nmid D_k$ pour tout $k \ge 0$. -/
theorem prop1_seven_not_dvd_D (k : ℕ) : ¬ ((7 : ℤ) ∣ D k) := by
  have hP := P_mod_7_periodic k
  have hsq : P k ^ 2 % 7 = P (k % 6) ^ 2 % 7 := by
    rw [sq, sq, Int.mul_emod, hP, ← Int.mul_emod]
  have hlt : k % 6 < 6 := Nat.mod_lt k (by decide)
  unfold D
  intro hdvd
  have h0 : (P k ^ 2 - 2) % 7 = 0 := Int.emod_eq_zero_of_dvd hdvd
  have hmod : (P (k % 6) ^ 2 - 2) % 7 = 0 := by omega
  interval_cases h : k % 6 <;> simp [P] at hmod

/-- Corollaire 1 : $(P_k^2 - 1, P_k)$ résout $x^2 - D_k y^2 = 1$. -/
theorem cor1_fundamental_solution (k : ℕ) :
    (P k ^ 2 - 1) ^ 2 - D k * (P k) ^ 2 = 1 := by
  unfold D
  ring

end PellNormForms
