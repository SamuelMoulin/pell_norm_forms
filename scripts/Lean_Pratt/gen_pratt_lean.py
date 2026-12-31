# Generate lean/PellNormForms/Paper01_PrattCertificates.lean from the PARI/GP certificates.
# Usage: gp -q pratt_certificates.gp > certs.txt && python3 -I gen_pratt_lean.py certs.txt > ../../lean/PellNormForms/Paper01_PrattCertificates.lean
import re
header = """import Mathlib.NumberTheory.LucasPrimality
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
"""
import sys
lines=[l.split(' ',2) for l in open(sys.argv[1]).read().strip().split('\n') if l[:1].isdigit()]
out=[header.rstrip()+"\n"]
names={}
for p,a,rest in lines:
    fs=re.findall(r'\[([^\]]*)\]',rest)
    qs=[int(x) for x in fs[0].split(',')]; es=[int(x) for x in fs[1].split(',')]
    p=int(p); a=int(a); name=f"prime_{p}"; names[p]=name
    fl=", ".join(f"({q}, {e})" for q,e in zip(qs,es))
    for q in qs: assert q in names or q<10**6, q
    primeproofs=[names.get(q,"by norm_num") for q in qs]
    pat=" | ".join("rfl" for _ in qs)
    s=f'''theorem {name} : Nat.Prime {p} := by
  apply prime_of_pratt {p} ({a} : ZMod {p}) [{fl}] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with {pat}
''' + "".join(f"    · exact {pp}\n" for pp in primeproofs) + f'''  · change ({a} : ZMod {p}) ^ {p-1} = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with {pat}
''' + "".join(f"    · change ({a} : ZMod {p}) ^ {(p-1)//q} ≠ 1\n      reduce_mod_char\n      decide\n" for q in qs)
    out.append(s)
P=[0,1]
for i in range(200): P.append(2*P[-1]+P[-2])
for k in (27,31,39,83,139):
    d=P[k]**2-2
    out.append(f'''/-- `D_{{{k}}}` est premier ({len(str(d))} chiffres ; certificat de Pratt vérifié par le noyau Lean). -/
theorem D{k}_prime : D {k} = {d} ∧ Nat.Prime {d} := ⟨by rw [D_eq_PP]; decide +kernel, {names[d]}⟩
''')
out.append("end PellNormForms\n")
sys.stdout.write("\n".join(out))
