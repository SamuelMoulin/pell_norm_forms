import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import PellNormForms.Core

/-!
# Certificats de Pratt vérifiés par Lean pour `D_27`, `D_31`, `D_39`, `D_83`, `D_139`

Chaque primalité est prouvée par le critère de
Lucas (`lucas_primality`, Mathlib) avec une factorisation complète de `p - 1`,
récursivement jusqu'à des facteurs `< 10^6` traités par `norm_num`.
Les certificats ont été produits par PARI/GP ; Lean les revérifie entièrement
(exponentiation modulaire par `reduce_mod_char`, aucun `native_decide`).
-/

namespace PellNormForms

-- Les certificats contiennent des entiers de plus de 100 chiffres.
set_option linter.style.longLine false

/-- Critère de Pratt : factorisation complète de `p - 1` en premiers, témoin `a`. -/
theorem prime_of_pratt (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (hfac : p - 1 = (fs.map (fun x => x.1 ^ x.2)).prod)
    (hprime : ∀ x ∈ fs, x.1.Prime)
    (hpow : a ^ (p - 1) = 1)
    (hq : ∀ x ∈ fs, a ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p a hpow ?_
  intro q hqp hqd
  have hqd' : q ∣ (fs.map (fun x => x.1 ^ x.2)).prod := hfac ▸ hqd
  obtain ⟨y, hy, hdy⟩ := (Nat.Prime.prime hqp).dvd_prod_iff.mp hqd'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hqx : q = x.1 :=
    (Nat.prime_dvd_prime_iff_eq hqp (hprime x hx)).mp (hqp.dvd_of_dvd_pow hdy)
  exact hqx ▸ hq x hx

/-- Évaluation linéaire de la suite de Pell (évite la double récursion de `P`). -/
def PP : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((PP n).2, 2 * (PP n).2 + (PP n).1)

lemma PP_eq (n : ℕ) : PP n = (P n, P (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PP, ih]
    rfl

lemma D_eq_PP (k : ℕ) : D k = (PP k).1 ^ 2 - 2 := by
  simp [D, PP_eq]

theorem prime_2656894687499241001 : Nat.Prime 2656894687499241001 := by
  apply prime_of_pratt 2656894687499241001 (11 : ZMod 2656894687499241001) [(2, 3), (3, 2), (5, 3), (7, 2), (17, 1), (29, 1), (31, 2), (41, 1), (269, 1), (1153, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (11 : ZMod 2656894687499241001) ^ 2656894687499241000 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 2656894687499241001) ^ 1328447343749620500 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 885631562499747000 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 531378937499848200 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 379556383928463000 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 156287922794073000 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 91617058189629000 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 85706280241911000 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 64802309451201000 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 9876931923789000 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 2656894687499241001) ^ 2304331905897000 ≠ 1
      reduce_mod_char
      decide

theorem prime_58451683124983302023 : Nat.Prime 58451683124983302023 := by
  apply prime_of_pratt 58451683124983302023 (5 : ZMod 58451683124983302023) [(2, 1), (11, 1), (2656894687499241001, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_2656894687499241001
  · change (5 : ZMod 58451683124983302023) ^ 58451683124983302022 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · change (5 : ZMod 58451683124983302023) ^ 29225841562491651011 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 58451683124983302023) ^ 5313789374998482002 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 58451683124983302023) ^ 22 ≠ 1
      reduce_mod_char
      decide

theorem prime_20222329 : Nat.Prime 20222329 := by
  apply prime_of_pratt 20222329 (19 : ZMod 20222329) [(2, 3), (3, 1), (7, 1), (120371, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (19 : ZMod 20222329) ^ 20222328 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (19 : ZMod 20222329) ^ 10111164 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 20222329) ^ 6740776 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 20222329) ^ 2888904 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 20222329) ^ 168 ≠ 1
      reduce_mod_char
      decide

theorem prime_267938417432929 : Nat.Prime 267938417432929 := by
  apply prime_of_pratt 267938417432929 (14 : ZMod 267938417432929) [(2, 5), (3, 1), (11, 1), (12547, 1), (20222329, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_20222329
  · change (14 : ZMod 267938417432929) ^ 267938417432928 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 267938417432929) ^ 133969208716464 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 267938417432929) ^ 89312805810976 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 267938417432929) ^ 24358037948448 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 267938417432929) ^ 21354779424 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 267938417432929) ^ 13249632 ≠ 1
      reduce_mod_char
      decide

theorem prime_67453191674820837076799 : Nat.Prime 67453191674820837076799 := by
  apply prime_of_pratt 67453191674820837076799 (11 : ZMod 67453191674820837076799) [(2, 1), (2939, 1), (42829, 1), (267938417432929, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_267938417432929
  · change (11 : ZMod 67453191674820837076799) ^ 67453191674820837076798 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (11 : ZMod 67453191674820837076799) ^ 33726595837410418538399 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 67453191674820837076799) ^ 22951068960469832282 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 67453191674820837076799) ^ 1574942017670756662 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 67453191674820837076799) ^ 251748862 ≠ 1
      reduce_mod_char
      decide

theorem prime_6915541 : Nat.Prime 6915541 := by
  apply prime_of_pratt 6915541 (2 : ZMod 6915541) [(2, 2), (3, 1), (5, 1), (115259, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 6915541) ^ 6915540 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (2 : ZMod 6915541) ^ 3457770 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6915541) ^ 2305180 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6915541) ^ 1383108 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6915541) ^ 60 ≠ 1
      reduce_mod_char
      decide

theorem prime_83203985077 : Nat.Prime 83203985077 := by
  apply prime_of_pratt 83203985077 (2 : ZMod 83203985077) [(2, 2), (3, 1), (113, 1), (3203, 1), (19157, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 83203985077) ^ 83203985076 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 83203985077) ^ 41601992538 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 83203985077) ^ 27734661692 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 83203985077) ^ 736318452 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 83203985077) ^ 25976892 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 83203985077) ^ 4343268 ≠ 1
      reduce_mod_char
      decide

theorem prime_93854095166857 : Nat.Prime 93854095166857 := by
  apply prime_of_pratt 93854095166857 (5 : ZMod 93854095166857) [(2, 3), (3, 1), (47, 1), (83203985077, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_83203985077
  · change (5 : ZMod 93854095166857) ^ 93854095166856 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (5 : ZMod 93854095166857) ^ 46927047583428 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 93854095166857) ^ 31284698388952 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 93854095166857) ^ 1996895641848 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 93854095166857) ^ 1128 ≠ 1
      reduce_mod_char
      decide

theorem prime_590424850203277364161 : Nat.Prime 590424850203277364161 := by
  apply prime_of_pratt 590424850203277364161 (7 : ZMod 590424850203277364161) [(2, 6), (3, 1), (5, 1), (6553, 1), (93854095166857, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_93854095166857
  · change (7 : ZMod 590424850203277364161) ^ 590424850203277364160 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 590424850203277364161) ^ 295212425101638682080 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 590424850203277364161) ^ 196808283401092454720 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 590424850203277364161) ^ 118084970040655472832 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 590424850203277364161) ^ 90099931360182720 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 590424850203277364161) ^ 6290880 ≠ 1
      reduce_mod_char
      decide

theorem prime_89828359697991704817001174223 : Nat.Prime 89828359697991704817001174223 := by
  apply prime_of_pratt 89828359697991704817001174223 (5 : ZMod 89828359697991704817001174223) [(2, 1), (11, 1), (6915541, 1), (590424850203277364161, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_6915541
    · exact prime_590424850203277364161
  · change (5 : ZMod 89828359697991704817001174223) ^ 89828359697991704817001174222 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (5 : ZMod 89828359697991704817001174223) ^ 44914179848995852408500587111 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 89828359697991704817001174223) ^ 8166214517999245892454652202 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 89828359697991704817001174223) ^ 12989346704472102011542 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 89828359697991704817001174223) ^ 152141902 ≠ 1
      reduce_mod_char
      decide

theorem prime_1080704701 : Nat.Prime 1080704701 := by
  apply prime_of_pratt 1080704701 (6 : ZMod 1080704701) [(2, 2), (3, 3), (5, 2), (400261, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (6 : ZMod 1080704701) ^ 1080704700 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (6 : ZMod 1080704701) ^ 540352350 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1080704701) ^ 360234900 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1080704701) ^ 216140940 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1080704701) ^ 2700 ≠ 1
      reduce_mod_char
      decide

theorem prime_1246369 : Nat.Prime 1246369 := by
  apply prime_of_pratt 1246369 (7 : ZMod 1246369) [(2, 5), (3, 1), (12983, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (7 : ZMod 1246369) ^ 1246368 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · change (7 : ZMod 1246369) ^ 623184 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 1246369) ^ 415456 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 1246369) ^ 96 ≠ 1
      reduce_mod_char
      decide

theorem prime_3447827 : Nat.Prime 3447827 := by
  apply prime_of_pratt 3447827 (2 : ZMod 3447827) [(2, 1), (43, 1), (47, 1), (853, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 3447827) ^ 3447826 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (2 : ZMod 3447827) ^ 1723913 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 3447827) ^ 80182 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 3447827) ^ 73358 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 3447827) ^ 4042 ≠ 1
      reduce_mod_char
      decide

theorem prime_13221919 : Nat.Prime 13221919 := by
  apply prime_of_pratt 13221919 (6 : ZMod 13221919) [(2, 1), (3, 2), (23, 1), (109, 1), (293, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (6 : ZMod 13221919) ^ 13221918 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 13221919) ^ 6610959 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 13221919) ^ 4407306 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 13221919) ^ 574866 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 13221919) ^ 121302 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 13221919) ^ 45126 ≠ 1
      reduce_mod_char
      decide

theorem prime_86590762538060410982629 : Nat.Prime 86590762538060410982629 := by
  apply prime_of_pratt 86590762538060410982629 (2 : ZMod 86590762538060410982629) [(2, 2), (3, 1), (127, 1), (1246369, 1), (3447827, 1), (13221919, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_1246369
    · exact prime_3447827
    · exact prime_13221919
  · change (2 : ZMod 86590762538060410982629) ^ 86590762538060410982628 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 86590762538060410982629) ^ 43295381269030205491314 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 86590762538060410982629) ^ 28863587512686803660876 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 86590762538060410982629) ^ 681817027858743393564 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 86590762538060410982629) ^ 69474419323699812 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 86590762538060410982629) ^ 25114590302257164 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 86590762538060410982629) ^ 6549031387808412 ≠ 1
      reduce_mod_char
      decide

theorem prime_699491953 : Nat.Prime 699491953 := by
  apply prime_of_pratt 699491953 (7 : ZMod 699491953) [(2, 4), (3, 2), (103, 1), (47161, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (7 : ZMod 699491953) ^ 699491952 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (7 : ZMod 699491953) ^ 349745976 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 699491953) ^ 233163984 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 699491953) ^ 6791184 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 699491953) ^ 14832 ≠ 1
      reduce_mod_char
      decide

theorem prime_770840132207 : Nat.Prime 770840132207 := by
  apply prime_of_pratt 770840132207 (5 : ZMod 770840132207) [(2, 1), (19, 1), (29, 1), (699491953, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_699491953
  · change (5 : ZMod 770840132207) ^ 770840132206 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (5 : ZMod 770840132207) ^ 385420066103 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 770840132207) ^ 40570533274 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 770840132207) ^ 26580694214 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 770840132207) ^ 1102 ≠ 1
      reduce_mod_char
      decide

theorem prime_5305567283 : Nat.Prime 5305567283 := by
  apply prime_of_pratt 5305567283 (2 : ZMod 5305567283) [(2, 1), (241, 1), (1021, 1), (10781, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 5305567283) ^ 5305567282 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (2 : ZMod 5305567283) ^ 2652783641 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 5305567283) ^ 22014802 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 5305567283) ^ 5196442 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 5305567283) ^ 492122 ≠ 1
      reduce_mod_char
      decide

theorem prime_83626351514647 : Nat.Prime 83626351514647 := by
  apply prime_of_pratt 83626351514647 (3 : ZMod 83626351514647) [(2, 1), (3, 1), (37, 1), (71, 1), (5305567283, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_5305567283
  · change (3 : ZMod 83626351514647) ^ 83626351514646 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 83626351514647) ^ 41813175757323 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 83626351514647) ^ 27875450504882 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 83626351514647) ^ 2260171662558 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 83626351514647) ^ 1177835936826 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 83626351514647) ^ 15762 ≠ 1
      reduce_mod_char
      decide

theorem prime_773550574290474578123231149 : Nat.Prime 773550574290474578123231149 := by
  apply prime_of_pratt 773550574290474578123231149 (2 : ZMod 773550574290474578123231149) [(2, 2), (3, 1), (770840132207, 1), (83626351514647, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_770840132207
    · exact prime_83626351514647
  · change (2 : ZMod 773550574290474578123231149) ^ 773550574290474578123231148 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (2 : ZMod 773550574290474578123231149) ^ 386775287145237289061615574 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 773550574290474578123231149) ^ 257850191430158192707743716 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 773550574290474578123231149) ^ 1003516218175764 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 773550574290474578123231149) ^ 9250081586484 ≠ 1
      reduce_mod_char
      decide

theorem prime_434183963760614910481440382013610344704609670485152062564927159 : Nat.Prime 434183963760614910481440382013610344704609670485152062564927159 := by
  apply prime_of_pratt 434183963760614910481440382013610344704609670485152062564927159 (17 : ZMod 434183963760614910481440382013610344704609670485152062564927159) [(2, 1), (2999, 1), (1080704701, 1), (86590762538060410982629, 1), (773550574290474578123231149, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_1080704701
    · exact prime_86590762538060410982629
    · exact prime_773550574290474578123231149
  · change (17 : ZMod 434183963760614910481440382013610344704609670485152062564927159) ^ 434183963760614910481440382013610344704609670485152062564927158 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (17 : ZMod 434183963760614910481440382013610344704609670485152062564927159) ^ 217091981880307455240720191006805172352304835242576031282463579 ≠ 1
      reduce_mod_char
      decide
    · change (17 : ZMod 434183963760614910481440382013610344704609670485152062564927159) ^ 144776246669094668383274552188599648117575748744632231598842 ≠ 1
      reduce_mod_char
      decide
    · change (17 : ZMod 434183963760614910481440382013610344704609670485152062564927159) ^ 401760039869221324393443516642582222564616817082904558 ≠ 1
      reduce_mod_char
      decide
    · change (17 : ZMod 434183963760614910481440382013610344704609670485152062564927159) ^ 5014206493097599765360408424883520831102 ≠ 1
      reduce_mod_char
      decide
    · change (17 : ZMod 434183963760614910481440382013610344704609670485152062564927159) ^ 561287106740063352270373299454296142 ≠ 1
      reduce_mod_char
      decide

theorem prime_29090701 : Nat.Prime 29090701 := by
  apply prime_of_pratt 29090701 (10 : ZMod 29090701) [(2, 2), (3, 2), (5, 2), (32323, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (10 : ZMod 29090701) ^ 29090700 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (10 : ZMod 29090701) ^ 14545350 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 29090701) ^ 9696900 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 29090701) ^ 5818140 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 29090701) ^ 900 ≠ 1
      reduce_mod_char
      decide

theorem prime_3440927129 : Nat.Prime 3440927129 := by
  apply prime_of_pratt 3440927129 (3 : ZMod 3440927129) [(2, 3), (2719, 1), (158189, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 3440927129) ^ 3440927128 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · change (3 : ZMod 3440927129) ^ 1720463564 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 3440927129) ^ 1265512 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 3440927129) ^ 21752 ≠ 1
      reduce_mod_char
      decide

theorem prime_158010031 : Nat.Prime 158010031 := by
  apply prime_of_pratt 158010031 (3 : ZMod 158010031) [(2, 1), (3, 2), (5, 1), (149, 1), (11783, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 158010031) ^ 158010030 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 158010031) ^ 79005015 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 158010031) ^ 52670010 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 158010031) ^ 31602006 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 158010031) ^ 1060470 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 158010031) ^ 13410 ≠ 1
      reduce_mod_char
      decide

theorem prime_599806077677 : Nat.Prime 599806077677 := by
  apply prime_of_pratt 599806077677 (3 : ZMod 599806077677) [(2, 2), (13, 1), (73, 1), (158010031, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_158010031
  · change (3 : ZMod 599806077677) ^ 599806077676 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (3 : ZMod 599806077677) ^ 299903038838 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 599806077677) ^ 46138929052 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 599806077677) ^ 8216521612 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 599806077677) ^ 3796 ≠ 1
      reduce_mod_char
      decide

theorem prime_451318099 : Nat.Prime 451318099 := by
  apply prime_of_pratt 451318099 (2 : ZMod 451318099) [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (42473, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 451318099) ^ 451318098 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 451318099) ^ 225659049 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 451318099) ^ 150439366 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 451318099) ^ 64474014 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 451318099) ^ 41028918 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 451318099) ^ 19622526 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 451318099) ^ 10626 ≠ 1
      reduce_mod_char
      decide

theorem prime_357443934409 : Nat.Prime 357443934409 := by
  apply prime_of_pratt 357443934409 (29 : ZMod 357443934409) [(2, 3), (3, 2), (11, 1), (451318099, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_451318099
  · change (29 : ZMod 357443934409) ^ 357443934408 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (29 : ZMod 357443934409) ^ 178721967204 ≠ 1
      reduce_mod_char
      decide
    · change (29 : ZMod 357443934409) ^ 119147978136 ≠ 1
      reduce_mod_char
      decide
    · change (29 : ZMod 357443934409) ^ 32494903128 ≠ 1
      reduce_mod_char
      decide
    · change (29 : ZMod 357443934409) ^ 792 ≠ 1
      reduce_mod_char
      decide

theorem prime_93483402369985717451 : Nat.Prime 93483402369985717451 := by
  apply prime_of_pratt 93483402369985717451 (2 : ZMod 93483402369985717451) [(2, 1), (5, 2), (31, 1), (168731, 1), (357443934409, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_357443934409
  · change (2 : ZMod 93483402369985717451) ^ 93483402369985717450 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 93483402369985717451) ^ 46741701184992858725 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 93483402369985717451) ^ 18696680473997143490 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 93483402369985717451) ^ 3015593624838248950 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 93483402369985717451) ^ 554038098333950 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 93483402369985717451) ^ 261533050 ≠ 1
      reduce_mod_char
      decide

theorem prime_8653010690170617978699463 : Nat.Prime 8653010690170617978699463 := by
  apply prime_of_pratt 8653010690170617978699463 (3 : ZMod 8653010690170617978699463) [(2, 1), (3, 1), (15427, 1), (93483402369985717451, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_93483402369985717451
  · change (3 : ZMod 8653010690170617978699463) ^ 8653010690170617978699462 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (3 : ZMod 8653010690170617978699463) ^ 4326505345085308989349731 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 8653010690170617978699463) ^ 2884336896723539326233154 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 8653010690170617978699463) ^ 560900414219914304706 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 8653010690170617978699463) ^ 92562 ≠ 1
      reduce_mod_char
      decide

theorem prime_96567599302304096642286007081 : Nat.Prime 96567599302304096642286007081 := by
  apply prime_of_pratt 96567599302304096642286007081 (7 : ZMod 96567599302304096642286007081) [(2, 3), (3, 2), (5, 1), (31, 1), (8653010690170617978699463, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_8653010690170617978699463
  · change (7 : ZMod 96567599302304096642286007081) ^ 96567599302304096642286007080 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 96567599302304096642286007081) ^ 48283799651152048321143003540 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 96567599302304096642286007081) ^ 32189199767434698880762002360 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 96567599302304096642286007081) ^ 19313519860460819328457201416 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 96567599302304096642286007081) ^ 3115083848461422472331806680 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 96567599302304096642286007081) ^ 11160 ≠ 1
      reduce_mod_char
      decide

theorem prime_8987299 : Nat.Prime 8987299 := by
  apply prime_of_pratt 8987299 (2 : ZMod 8987299) [(2, 1), (3, 1), (967, 1), (1549, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 8987299) ^ 8987298 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (2 : ZMod 8987299) ^ 4493649 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 8987299) ^ 2995766 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 8987299) ^ 9294 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 8987299) ^ 5802 ≠ 1
      reduce_mod_char
      decide

theorem prime_467339549 : Nat.Prime 467339549 := by
  apply prime_of_pratt 467339549 (2 : ZMod 467339549) [(2, 2), (13, 1), (8987299, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_8987299
  · change (2 : ZMod 467339549) ^ 467339548 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · change (2 : ZMod 467339549) ^ 233669774 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 467339549) ^ 35949196 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 467339549) ^ 52 ≠ 1
      reduce_mod_char
      decide

theorem prime_12120469 : Nat.Prime 12120469 := by
  apply prime_of_pratt 12120469 (6 : ZMod 12120469) [(2, 2), (3, 1), (151, 1), (6689, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (6 : ZMod 12120469) ^ 12120468 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (6 : ZMod 12120469) ^ 6060234 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 12120469) ^ 4040156 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 12120469) ^ 80268 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 12120469) ^ 1812 ≠ 1
      reduce_mod_char
      decide

theorem prime_1419150732603312503 : Nat.Prime 1419150732603312503 := by
  apply prime_of_pratt 1419150732603312503 (5 : ZMod 1419150732603312503) [(2, 1), (191, 1), (2833, 1), (108193, 1), (12120469, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_12120469
  · change (5 : ZMod 1419150732603312503) ^ 1419150732603312502 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 1419150732603312503) ^ 709575366301656251 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 1419150732603312503) ^ 7430108547661322 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 1419150732603312503) ^ 500935662761494 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 1419150732603312503) ^ 13116844274614 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 1419150732603312503) ^ 117087113758 ≠ 1
      reduce_mod_char
      decide

theorem prime_62969144001153167321309432314648423 : Nat.Prime 62969144001153167321309432314648423 := by
  apply prime_of_pratt 62969144001153167321309432314648423 (5 : ZMod 62969144001153167321309432314648423) [(2, 1), (3, 4), (586073, 1), (467339549, 1), (1419150732603312503, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_467339549
    · exact prime_1419150732603312503
  · change (5 : ZMod 62969144001153167321309432314648423) ^ 62969144001153167321309432314648422 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 62969144001153167321309432314648423) ^ 31484572000576583660654716157324211 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 62969144001153167321309432314648423) ^ 20989714667051055773769810771549474 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 62969144001153167321309432314648423) ^ 107442492660731969091409145814 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 62969144001153167321309432314648423) ^ 134739600224061429308456478 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 62969144001153167321309432314648423) ^ 44371004823174474 ≠ 1
      reduce_mod_char
      decide

theorem prime_2870127719299473942329391493251882835306156409616476310921644100137 : Nat.Prime 2870127719299473942329391493251882835306156409616476310921644100137 := by
  apply prime_of_pratt 2870127719299473942329391493251882835306156409616476310921644100137 (3 : ZMod 2870127719299473942329391493251882835306156409616476310921644100137) [(2, 3), (59, 1), (96567599302304096642286007081, 1), (62969144001153167321309432314648423, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_96567599302304096642286007081
    · exact prime_62969144001153167321309432314648423
  · change (3 : ZMod 2870127719299473942329391493251882835306156409616476310921644100137) ^ 2870127719299473942329391493251882835306156409616476310921644100136 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change (3 : ZMod 2870127719299473942329391493251882835306156409616476310921644100137) ^ 1435063859649736971164695746625941417653078204808238155460822050068 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2870127719299473942329391493251882835306156409616476310921644100137) ^ 48646232530499558344565957512743776869595871349431801880027866104 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2870127719299473942329391493251882835306156409616476310921644100137) ^ 29721435968544294975658052052514055656 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2870127719299473942329391493251882835306156409616476310921644100137) ^ 45579906870687533615158995342232 ≠ 1
      reduce_mod_char
      decide

theorem prime_4517581030177371985226462210378463582771890188736333713390667813615639 : Nat.Prime 4517581030177371985226462210378463582771890188736333713390667813615639 := by
  apply prime_of_pratt 4517581030177371985226462210378463582771890188736333713390667813615639 (7 : ZMod 4517581030177371985226462210378463582771890188736333713390667813615639) [(2, 1), (787, 1), (2870127719299473942329391493251882835306156409616476310921644100137, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_2870127719299473942329391493251882835306156409616476310921644100137
  · change (7 : ZMod 4517581030177371985226462210378463582771890188736333713390667813615639) ^ 4517581030177371985226462210378463582771890188736333713390667813615638 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · change (7 : ZMod 4517581030177371985226462210378463582771890188736333713390667813615639) ^ 2258790515088685992613231105189231791385945094368166856695333906807819 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 4517581030177371985226462210378463582771890188736333713390667813615639) ^ 5740255438598947884658782986503765670612312819232952621843288200274 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 4517581030177371985226462210378463582771890188736333713390667813615639) ^ 1574 ≠ 1
      reduce_mod_char
      decide

theorem prime_6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529 : Nat.Prime 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529 := by
  apply prime_of_pratt 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529 (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) [(2, 3), (3, 1), (31, 1), (3440927129, 1), (599806077677, 1), (4517581030177371985226462210378463582771890188736333713390667813615639, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_3440927129
    · exact prime_599806077677
    · exact prime_4517581030177371985226462210378463582771890188736333713390667813615639
  · change (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) ^ 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977528 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · change (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) ^ 3468448323759154492236074907730615037226679155177584240895414870017768281818710803267017988764 ≠ 1
      reduce_mod_char
      decide
    · change (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) ^ 2312298882506102994824049938487076691484452770118389493930276580011845521212473868844678659176 ≠ 1
      reduce_mod_char
      decide
    · change (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) ^ 223770859597364805950714510176168712079140590656618338122284830323726985923787793759162450888 ≠ 1
      reduce_mod_char
      decide
    · change (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) ^ 2015996383374240583771499514211662363412218111624870879906050384723371618846457008632 ≠ 1
      reduce_mod_char
      decide
    · change (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) ^ 11565232340399656687742398845118113160277960472959644991388025034741092853445200664 ≠ 1
      reduce_mod_char
      decide
    · change (22 : ZMod 6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529) ^ 1535533419584495725903752 ≠ 1
      reduce_mod_char
      decide

theorem prime_3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079 : Nat.Prime 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079 := by
  apply prime_of_pratt 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079 (11 : ZMod 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079) [(2, 1), (61, 1), (131, 1), (29090701, 1), (6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_29090701
    · exact prime_6936896647518308984472149815461230074453358310355168481790829740035536563637421606534035977529
  · change (11 : ZMod 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079) ^ 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823078 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079) ^ 1612577297250692431874907588292323479114349906953787614176232171321668654666823541593670703981801012911539 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079) ^ 52871386795104669897537953714502409151290160883730741448401054797431759169404050544054777179731180751198 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079) ^ 24619500721384617280532940279272114184951906976393704033224918646132345872775931932727797007355740655138 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079) ^ 110865482220637614189833898350701379049913572516096302675981040905247945360053272115626962992868478 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079) ^ 464927583382 ≠ 1
      reduce_mod_char
      decide

/-- `D_{27}` est premier (20 chiffres ; certificat de Pratt vérifié par le noyau Lean). -/
theorem D27_prime : D 27 = 58451683124983302023 ∧ Nat.Prime 58451683124983302023 := ⟨by rw [D_eq_PP]; decide +kernel, prime_58451683124983302023⟩

/-- `D_{31}` est premier (23 chiffres ; certificat de Pratt vérifié par le noyau Lean). -/
theorem D31_prime : D 31 = 67453191674820837076799 ∧ Nat.Prime 67453191674820837076799 := ⟨by rw [D_eq_PP]; decide +kernel, prime_67453191674820837076799⟩

/-- `D_{39}` est premier (29 chiffres ; certificat de Pratt vérifié par le noyau Lean). -/
theorem D39_prime : D 39 = 89828359697991704817001174223 ∧ Nat.Prime 89828359697991704817001174223 := ⟨by rw [D_eq_PP]; decide +kernel, prime_89828359697991704817001174223⟩

/-- `D_{83}` est premier (63 chiffres ; certificat de Pratt vérifié par le noyau Lean). -/
theorem D83_prime : D 83 = 434183963760614910481440382013610344704609670485152062564927159 ∧ Nat.Prime 434183963760614910481440382013610344704609670485152062564927159 := ⟨by rw [D_eq_PP]; decide +kernel, prime_434183963760614910481440382013610344704609670485152062564927159⟩

/-- `D_{139}` est premier (106 chiffres ; certificat de Pratt vérifié par le noyau Lean). -/
theorem D139_prime : D 139 = 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079 ∧ Nat.Prime 3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079 := ⟨by rw [D_eq_PP]; decide +kernel, prime_3225154594501384863749815176584646958228699813907575228352464342643337309333647083187341407963602025823079⟩

end PellNormForms
