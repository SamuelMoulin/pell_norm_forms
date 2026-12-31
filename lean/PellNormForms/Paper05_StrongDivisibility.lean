import Mathlib.Data.Nat.DvdSequence
import PellNormForms.Core
import PellNormForms.Paper01_PellNormForms
import PellNormForms.Paper02_PrimeDivisorClasses

/-!
# Divisibilité forte de la suite de Pell et conséquences pour `D_k`

On montre que `P` est une suite à divisibilité forte,
`gcd(P_m, P_n) = P_{gcd(m,n)}` (structure `IsStrongDvdSequence` de Mathlib), sur le modèle de
`Nat.fib_gcd`, puis on en tire des contraintes sur les diviseurs premiers de `D_k = P_k^2 - 2`.
-/

namespace PellNormForms

/-- Version à valeurs naturelles de la suite de Pell. -/
def Pn : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * Pn (k + 1) + Pn k

lemma Pn_add_two (k : ℕ) : Pn (k + 2) = 2 * Pn (k + 1) + Pn k := rfl

lemma Pn_cast (k : ℕ) : (Pn k : ℤ) = P k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | k + 2, ih =>
      rw [Pn_add_two]; push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]; rfl

/-- Formule d'addition : `P_{m+n+1} = P_{m+1} P_{n+1} + P_m P_n`. -/
theorem Pn_add (m n : ℕ) : Pn (m + n + 1) = Pn (m + 1) * Pn (n + 1) + Pn m * Pn n := by
  induction n generalizing m with
  | zero => simp [Pn]
  | succ n ih =>
    have h := ih (m + 1)
    rw [show m + (n + 1) + 1 = m + 1 + n + 1 by omega, h, Pn_add_two m, Pn_add_two n]
    ring

/-- Termes consécutifs premiers entre eux. -/
theorem Pn_coprime_succ (n : ℕ) : Nat.Coprime (Pn n) (Pn (n + 1)) := by
  induction n with
  | zero => simp [Pn]
  | succ n ih =>
    rw [Nat.Coprime, Pn_add_two, show 2 * Pn (n + 1) + Pn n = Pn n + 2 * Pn (n + 1) by ring,
      Nat.gcd_add_mul_right_right, Nat.gcd_comm]
    exact ih

theorem gcd_Pn_add_self (m n : ℕ) : Nat.gcd (Pn m) (Pn (n + m)) = Nat.gcd (Pn m) (Pn n) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [Pn]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  calc Nat.gcd (Pn m) (Pn (n' + 1 + m))
      = Nat.gcd (Pn m) (Pn n' * Pn m + Pn (n' + 1) * Pn (m + 1)) := by
        rw [show n' + 1 + m = n' + m + 1 by omega, Pn_add]; ring_nf
    _ = Nat.gcd (Pn m) (Pn (n' + 1) * Pn (m + 1)) := by
        rw [add_comm, Nat.gcd_add_mul_right_right (Pn m) _ (Pn n')]
    _ = Nat.gcd (Pn m) (Pn (n' + 1)) :=
        Nat.Coprime.gcd_mul_right_cancel_right (Pn (n' + 1)) (Pn_coprime_succ m).symm

theorem gcd_Pn_add_mul_self (m n : ℕ) :
    ∀ k, Nat.gcd (Pn m) (Pn (n + k * m)) = Nat.gcd (Pn m) (Pn n)
  | 0 => by simp
  | k + 1 => by
    rw [← gcd_Pn_add_mul_self m n k, add_mul, ← add_assoc, one_mul, gcd_Pn_add_self _ _]

/-- **Divisibilité forte** : `gcd(P_m, P_n) = P_{gcd(m,n)}`. -/
theorem Pn_gcd (m n : ℕ) : Pn (Nat.gcd m n) = Nat.gcd (Pn m) (Pn n) := by
  induction m, n using Nat.gcd.induction with
  | H0 => simp [Pn]
  | H1 m n _ h' =>
    rw [← Nat.gcd_rec m n] at h'
    conv_rhs => rw [← Nat.mod_add_div' n m]
    rwa [gcd_Pn_add_mul_self m (n % m) (n / m), Nat.gcd_comm (Pn m) _]

theorem isStrongDvdSequence_Pn : Nat.IsStrongDvdSequence Pn :=
  fun m n => (Pn_gcd m n).symm

/-- `d ∣ n ⇒ P_d ∣ P_n`. -/
theorem Pn_dvd_Pn {d n : ℕ} (h : d ∣ n) : Pn d ∣ Pn n :=
  isStrongDvdSequence_Pn.isDvdSequence d n h

/-- Énoncé dans `ℤ`, avec la suite `P` du dépôt. -/
theorem P_gcd (m n : ℕ) : Int.gcd (P m) (P n) = (P (Nat.gcd m n)).natAbs := by
  rw [← Pn_cast, ← Pn_cast, ← Pn_cast, Int.gcd_natCast_natCast, Int.natAbs_natCast, Pn_gcd]

/-! ## Conséquences pour `D_k` -/

/-- Cassini pour `P` : `P_{k+2} P_k - P_{k+1}^2 = (-1)^{k+1}`. -/
theorem cassini_P (k : ℕ) : P (k + 2) * P k - P (k + 1) ^ 2 = (-1 : ℤ) ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e1 : P (k + 3) = 2 * P (k + 2) + P (k + 1) := rfl
    have e2 : P (k + 2) = 2 * P (k + 1) + P k := rfl
    rw [e1, pow_succ]
    rw [e2] at ih ⊢
    linear_combination -ih

/-- `D_{k+1} = P_k P_{k+2} - c` avec `c = 1` (`k+1` impair) ou `c = 3` (`k+1` pair). -/
theorem D_succ_eq (k : ℕ) : D (k + 1) = P k * P (k + 2) - 2 - (-1 : ℤ) ^ (k + 1) := by
  unfold D; linear_combination -(cassini_P k)

/-- Un premier divisant `D_{k+1}` ne divise ni `P_k` ni `P_{k+2}`. -/
theorem prime_dvd_D_not_dvd_P_neighbors (k p : ℕ) (hp : p.Prime) (hdvd : (p : ℤ) ∣ D (k + 1)) :
    ¬ (p : ℤ) ∣ P k ∧ ¬ (p : ℤ) ∣ P (k + 2) := by
  have h3 : p ≠ 3 := by
    rintro rfl; exact (three_five_not_dvd_D (k + 1)).1 (by exact_mod_cast hdvd)
  have key : ∀ x : ℤ, (p : ℤ) ∣ x → (p : ℤ) ∣ P k * P (k + 2) → False := by
    intro _ _ hx
    have hc : (p : ℤ) ∣ 2 + (-1 : ℤ) ^ (k + 1) := by
      have := dvd_sub hx hdvd
      rw [D_succ_eq] at this
      have e : P k * P (k + 2) - (P k * P (k + 2) - 2 - (-1 : ℤ) ^ (k + 1)) =
          2 + (-1 : ℤ) ^ (k + 1) := by ring
      rwa [e] at this
    rcases neg_one_pow_eq_or ℤ (k + 1) with h | h <;> rw [h] at hc <;> norm_num at hc
    · have : p ∣ 3 := by exact_mod_cast hc
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
    · have : p ∣ 1 := by exact_mod_cast hc
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  constructor
  · intro h; exact key _ h (dvd_mul_of_dvd_left h _)
  · intro h; exact key _ h (dvd_mul_of_dvd_right h _)

/-- **Rang d'apparition** : si `p ∣ D_k` (`k ≥ 1`) et `p ∣ P_d`, alors `d ∤ k - 1` et `d ∤ k + 1`.
Autrement dit le rang d'apparition de `p` dans `P` ne divise ni `k - 1` ni `k + 1`. -/
theorem prime_dvd_D_rank (k d p : ℕ) (hp : p.Prime) (hdvd : (p : ℤ) ∣ D (k + 1))
    (hpd : (p : ℤ) ∣ P d) : ¬ d ∣ k ∧ ¬ d ∣ k + 2 := by
  obtain ⟨h1, h2⟩ := prime_dvd_D_not_dvd_P_neighbors k p hp hdvd
  constructor
  · intro hd; apply h1
    rw [← Pn_cast] at hpd ⊢
    exact dvd_trans hpd (by exact_mod_cast Pn_dvd_Pn hd)
  · intro hd; apply h2
    rw [← Pn_cast] at hpd ⊢
    exact dvd_trans hpd (by exact_mod_cast Pn_dvd_Pn hd)

/-- `gcd(D_k, P_k)` divise `2`. -/
theorem gcd_D_P_dvd_two (k : ℕ) : Int.gcd (D k) (P k) ∣ 2 := by
  have h1 : (Int.gcd (D k) (P k) : ℤ) ∣ D k := Int.gcd_dvd_left ..
  have h2 : (Int.gcd (D k) (P k) : ℤ) ∣ P k := Int.gcd_dvd_right ..
  have : (Int.gcd (D k) (P k) : ℤ) ∣ P k * P k - D k := dvd_sub (dvd_mul_of_dvd_left h2 _) h1
  have e : P k * P k - D k = 2 := by unfold D; ring
  rw [e] at this
  exact_mod_cast this

end PellNormForms
