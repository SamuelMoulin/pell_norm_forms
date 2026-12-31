import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import PellNormForms.Core
import PellNormForms.Paper01_PellNormForms

/-!
# Classes de congruence des diviseurs premiers de `D_k = P_k^2 - 2`

Ce fichier complète `mod_24_lock` (Paper 02) : ses hypothèses `p ≡ ±1 (mod 8)` et
`p ≡ ±1 (mod 12)` sont ici démontrées à partir de `p ∣ D_k` (critère des voisins +
réciprocité quadratique de Mathlib).

* `D_prime_dvd_mod_8`  : `p ∣ D_k`, `p ≠ 2` ⇒ `p ≡ ±1 (mod 8)` (donc `p ≠ 3, 5`).
* `D_prime_dvd_mod_24` : `k` impair ⇒ `p ≡ ±1 (mod 24)` (verrou modulo 24, sans hypothèse).
* `D_prime_dvd_mod_40` : `k` pair, `p ≠ 2` ⇒ `p ≡ 1, 9, 31, 39 (mod 40)`.
* `D_prime_index`      : `|D_k|` premier ⇒ `k = 0`, `k = 2` ou `k` impair.
-/

namespace PellNormForms

open ZMod

/-- Dans `ZMod p`, si `p ∣ D_k` alors `P_k^2 = 2`. -/
lemma P_sq_eq_two (k p : ℕ) (hdvd : (p : ℤ) ∣ D k) : ((P k : ℤ) : ZMod p) ^ 2 = 2 := by
  unfold D at hdvd
  have h0 : ((P k ^ 2 - 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at h0
  exact sub_eq_zero.mp h0

/-- Critère des voisins pour `d = 2` : `k` impair ⇒ `3` est un carré modulo `p`
(témoin explicite `H_k`). -/
lemma three_isSquare_of_odd (k p : ℕ) (hk : Odd k) (hdvd : (p : ℤ) ∣ D k) :
    IsSquare (3 : ZMod p) := by
  have hP := P_sq_eq_two k p hdvd
  have hid := pell_fundamental_identity k
  rw [hk.neg_one_pow] at hid
  have h : ((H k : ℤ) : ZMod p) ^ 2 - 2 * ((P k : ℤ) : ZMod p) ^ 2 = -1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hid
  refine ⟨(H k : ZMod p), ?_⟩
  rw [← sq]
  rw [hP] at h
  linear_combination -h

/-- Critère des voisins pour `d = 2` : `k` pair ⇒ `5` est un carré modulo `p`. -/
lemma five_isSquare_of_even (k p : ℕ) (hk : Even k) (hdvd : (p : ℤ) ∣ D k) :
    IsSquare (5 : ZMod p) := by
  have hP := P_sq_eq_two k p hdvd
  have hid := pell_fundamental_identity k
  rw [hk.neg_one_pow] at hid
  have h : ((H k : ℤ) : ZMod p) ^ 2 - 2 * ((P k : ℤ) : ZMod p) ^ 2 = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hid
  refine ⟨(H k : ZMod p), ?_⟩
  rw [← sq]
  rw [hP] at h
  linear_combination -h

/-- Tout diviseur premier impair de `D_k` est `≡ ±1 (mod 8)`. -/
theorem D_prime_dvd_mod_8 (k p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : (p : ℤ) ∣ D k) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have := Fact.mk hp
  exact (ZMod.exists_sq_eq_two_iff hp2).mp (prop1_quadratic_residue k p hdvd)

/-- Corollaire : `3` et `5` ne divisent jamais `D_k`. -/
theorem three_five_not_dvd_D (k : ℕ) : ¬ ((3 : ℤ) ∣ D k) ∧ ¬ ((5 : ℤ) ∣ D k) := by
  constructor
  · intro h
    have := D_prime_dvd_mod_8 k 3 Nat.prime_three (by decide) (by exact_mod_cast h)
    omega
  · intro h
    have := D_prime_dvd_mod_8 k 5 Nat.prime_five (by decide) (by exact_mod_cast h)
    omega

lemma not_isSquare_two_zmod3 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

lemma not_isSquare_two_zmod5 : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

lemma not_isSquare_three_zmod5 : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

/-- Réciprocité pour `3` : si `3` est un carré modulo le premier `p ≥ 5`,
alors `p ≡ ±1 (mod 12)`. -/
lemma mod_12_of_three_isSquare (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h : IsSquare (3 : ZMod p)) : p % 12 = 1 ∨ p % 12 = 11 := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hcast : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · have key := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) h4
      (by decide)).mp (by exact_mod_cast h)
    rw [hcast] at key
    have : p % 3 = 1 := by
      have h' : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases h' with h' | h'
      · exact h'
      · rw [h'] at key; exact absurd key not_isSquare_two_zmod3
    omega
  · have key := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) h4
      (by decide) hp3).mp (by exact_mod_cast h)
    rw [hcast] at key
    have : p % 3 = 2 := by
      have h' : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases h' with h' | h'
      · rw [h'] at key; exact absurd ⟨1, by simp⟩ key
      · exact h'
    omega

/-- Réciprocité pour `5` : si `5` est un carré modulo le premier `p ≠ 2, 5`,
alors `p ≡ ±1 (mod 5)`. -/
lemma mod_5_of_five_isSquare (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (h : IsSquare (5 : ZMod p)) : p % 5 = 1 ∨ p % 5 = 4 := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 : p % 5 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have key := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide)
    hp2).mpr (by exact_mod_cast h)
  rw [← ZMod.natCast_mod p 5] at key
  have h' : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases h' with h' | h' | h' | h'
  · exact Or.inl h'
  · rw [h'] at key; exact absurd key not_isSquare_two_zmod5
  · rw [h'] at key; exact absurd key not_isSquare_three_zmod5
  · exact Or.inr h'

/-- **Verrou modulo 24, démontré** : tout diviseur premier de `D_k`, `k` impair,
vérifie `p ≡ ±1 (mod 24)`. (Pour `k` impair, `D_k` est impair : `p ≠ 2` est automatique.) -/
theorem D_prime_dvd_mod_24 (k p : ℕ) (hp : p.Prime) (hk : Odd k) (hdvd : (p : ℤ) ∣ D k) :
    p % 24 = 1 ∨ p % 24 = 23 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hev : Even (D k) := ⟨D k / 2, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hk) ((D_even_iff k).mp hev)
  have h8 := D_prime_dvd_mod_8 k p hp hp2 hdvd
  have hp3 : p ≠ 3 := by omega
  have h12 := mod_12_of_three_isSquare p hp hp2 hp3 (three_isSquare_of_odd k p hk hdvd)
  omega

/-- Canal pair : tout diviseur premier impair de `D_k`, `k` pair, vérifie
`p ≡ 1, 9, 31, 39 (mod 40)`. -/
theorem D_prime_dvd_mod_40 (k p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : Even k)
    (hdvd : (p : ℤ) ∣ D k) :
    p % 40 = 1 ∨ p % 40 = 9 ∨ p % 40 = 31 ∨ p % 40 = 39 := by
  have h8 := D_prime_dvd_mod_8 k p hp hp2 hdvd
  have hp5 : p ≠ 5 := by omega
  have h5 := mod_5_of_five_isSquare p hp hp2 hp5 (five_isSquare_of_even k p hk hdvd)
  omega

/-- `P` est positive et croissante. -/
lemma P_nonneg_mono (k : ℕ) : 0 ≤ P k ∧ P k ≤ P (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨le_trans h0 h1, ?_⟩
    change P (k + 1) ≤ 2 * P (k + 1) + P k
    linarith

lemma P_ge_five (k : ℕ) (hk : 3 ≤ k) : 5 ≤ P k := by
  have hmono : Monotone P := monotone_nat_of_le_succ (fun n => (P_nonneg_mono n).2)
  have : P 3 = 5 := by decide
  exact this ▸ hmono hk

/-- **Indices premiers** : si `|D_k|` est premier, alors `k = 0`, `k = 2` ou `k` est impair. -/
theorem D_prime_index (k : ℕ) (h : (D k).natAbs.Prime) : k = 0 ∨ k = 2 ∨ Odd k := by
  rcases Nat.even_or_odd k with hk | hk
  · have hev : Even (D k) := (D_even_iff k).mpr hk
    have h2 : (D k).natAbs = 2 := by
      have : Even (D k).natAbs := Int.natAbs_even.mpr hev
      exact (Nat.Prime.even_iff h).mp this
    rcases Nat.lt_or_ge k 3 with hlt | hge
    · interval_cases k
      · left; rfl
      · exact absurd hk (by decide)
      · right; left; rfl
    · exfalso
      have h5 := P_ge_five k hge
      have : (D k).natAbs ≥ 23 := by unfold D; zify; rw [abs_of_nonneg (by nlinarith)]; nlinarith
      omega
  · right; right; exact hk

/-- Valeurs premières certifiées dans Lean (trial division `norm_num`). -/
theorem D3_prime : D 3 = 23 ∧ Nat.Prime 23 := ⟨by decide, by norm_num⟩
theorem D5_prime : D 5 = 839 ∧ Nat.Prime 839 := ⟨by decide, by norm_num⟩
theorem D7_prime : D 7 = 28559 ∧ Nat.Prime 28559 := ⟨by decide, by norm_num⟩

/-- Les deux écritures du facteur joint générique `ν_ℓ` de TN02 coïncident. -/
theorem nu_two_forms (l : ℚ) (hl : 2 ≤ l) :
    (l ^ 5 - 2 * l ^ 2 - l - 1) / ((l ^ 3 - 1) * (l ^ 2 + 1)) =
      1 - l / ((l - 1) * (l ^ 2 + 1)) := by
  have h1 : l - 1 ≠ 0 := by linarith
  have h2 : l ^ 2 + 1 ≠ 0 := by positivity
  have h3 : l ^ 3 - 1 ≠ 0 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) hl 3
    norm_num at this; linarith
  field_simp
  ring

end PellNormForms
