import PellNormForms.Core

namespace PellNormForms

/-- Théorème 2.1 : Identité de factorisation universelle
$D_k^{(d)} = y_{k-1} y_{k+1} - (d - y_1^2 N^{k-1})$. -/
theorem norm_form_factorization
    (d N y1 y_prev y_curr y_next : ℤ) (k : ℕ)
    (hcassini : y_next * y_prev - y_curr ^ 2 = -y1 ^ 2 * N ^ (k - 1)) :
    y_curr ^ 2 - d = y_prev * y_next - (d - y1 ^ 2 * N ^ (k - 1)) := by
  linarith

/-- Théorème 3.1 (Théorème des Voisins) :
Si $p \mid y^2 - d$ et $x^2 - d y^2 = N^k$, alors $d$ et $d^2 + N^k$
sont des carrés modulo $p$. -/
theorem neighbor_theorem
    (d N x y : ℤ) (k p : ℕ)
    (hpell : x ^ 2 - d * y ^ 2 = N ^ k)
    (hdvd : (p : ℤ) ∣ (y ^ 2 - d)) :
    IsSquare (d : ZMod p) ∧ IsSquare ((d ^ 2 + N ^ k : ℤ) : ZMod p) := by
  have hy : (y : ZMod p) ^ 2 = (d : ZMod p) := by
    have h0 : ((y ^ 2 - d : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  refine ⟨⟨(y : ZMod p), by rw [← sq, hy]⟩, ⟨(x : ZMod p), ?_⟩⟩
  have h1 : ((x ^ 2 - d * y ^ 2 : ℤ) : ZMod p) = ((N ^ k : ℤ) : ZMod p) := by
    rw [hpell]
  push_cast at h1 ⊢
  rw [hy] at h1
  rw [← sq]
  linear_combination -h1

/-- Couplage affine Fibonacci-Lucas :
si $L^2 - 5 F^2 = -4$, alors $(L^2 - 2) = 5(F^2 - 2) + 4$. -/
theorem fibonacci_lucas_affine_coupling (F L : ℤ) (h : L ^ 2 - 5 * F ^ 2 = -4) :
    L ^ 2 - 2 = 5 * (F ^ 2 - 2) + 4 := by
  linarith

end PellNormForms
