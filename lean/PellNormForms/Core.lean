import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace PellNormForms

/-- Suite de Pell : $P_0 = 0$, $P_1 = 1$, $P_{k+2} = 2 P_{k+1} + P_k$. -/
def P : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * P (k + 1) + P k

/-- Suite compagnon $H_k$ : $H_0 = 1$, $H_1 = 1$, $H_{k+2} = 2 H_{k+1} + H_k$. -/
def H : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | k + 2 => 2 * H (k + 1) + H k

/-- Forme norme de Pell $D_k = P_k^2 - 2$. -/
def D (k : ℕ) : ℤ := (P k) ^ 2 - 2

/-- Forme norme conjuguée $E_k = H_k^2 - 2$. -/
def E (k : ℕ) : ℤ := (H k) ^ 2 - 2

lemma PH_step (n : ℕ) :
    P (n + 1) = H n + P n ∧ H (n + 1) = H n + 2 * P n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hP, hH⟩ := ih
    constructor
    · change 2 * P (n + 1) + P n = H (n + 1) + P (n + 1)
      linarith
    · change 2 * H (n + 1) + H n = H (n + 1) + 2 * P (n + 1)
      linarith

/-- Identité fondamentale de Pell : $H_k^2 - 2 P_k^2 = (-1)^k$. -/
theorem pell_fundamental_identity (k : ℕ) :
    (H k) ^ 2 - 2 * (P k) ^ 2 = (-1 : ℤ) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hP, hH⟩ := PH_step k
    rw [hP, hH, pow_succ]
    linear_combination -ih

end PellNormForms
