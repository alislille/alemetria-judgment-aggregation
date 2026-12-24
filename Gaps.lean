module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace GapsVerification
open scoped BigOperators

abbrev Cube (n : ℕ) := Fin n → Bool

def IsTrade {n : ℕ} (k : ℕ) (g : Cube n → ℤ) : Prop :=
  ∀ (S : Finset (Fin n)) (a : Cube n), S.card < k →
    (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i), g x) = 0

def twiceVolume {n : ℕ} (g : Cube n → ℤ) : ℤ :=
  ∑ x : Cube n, |g x|

-- A proposition specifying the target; not an axiom or a theorem.
def GapsStatement : Prop :=
  ∀ (n k : ℕ) (g : Cube n → ℤ),
    0 < k → IsTrade k g → (∃ x, g x ≠ 0) →
    twiceVolume g < 2 * (2 : ℤ)^k →
    ∃ j : ℕ, j < k ∧ twiceVolume g = 2 * ((2 : ℤ)^k - (2 : ℤ)^j)

-- Scalar proof layer (corresponds to SMT queries 01, 03, 05, 06, 09, 10, 11).
-- Use definitions instead of implicit coercions between Int and Nat.
def ab (x : ℤ) : ℤ := if 0 ≤ x then x else -x

def excess (x : ℤ) : ℤ := ab x / 2

theorem split_reconstruction (p q : ℤ) (h : p % 2 = q % 2) :
    (p + q) / 2 + (p - q) / 2 = p ∧
    (p + q) / 2 - (p - q) / 2 = q := by
  omega

theorem split_contraction (p q : ℤ) (h : p % 2 = q % 2) :
    2 * ab ((p + q) / 2) ≤ ab p + ab q ∧
    2 * ab ((p - q) / 2) ≤ ab p + ab q := by
  unfold ab
  split_ifs <;> omega

theorem projection_excess (p q : ℤ) (h : p % 2 = 0 ∨ q % 2 = 0) :
    excess (p + q) ≤ excess p + excess q := by
  unfold excess ab
  split_ifs <;> omega

theorem typeA_both_minimal (M D E A B : ℤ)
    (_hm : 0 < M) (_hd : 0 < D) (hDM : 2*D ≤ M)
    (_he : 0 < E) (hED : E < D)
    (ha : M ≤ A) (hb : M ≤ B)
    (ha2 : A = M ∨ 3*M ≤ 2*A) (hb2 : B = M ∨ 3*M ≤ 2*B)
    (hs : A+B ≤ 2*M-D+2*E) : A = M ∧ B = M := by
  omega

theorem minimalW_one_minimal (M E A B : ℤ)
    (_hm : 0 < M) (_he : 0 ≤ E) (hEM : E < M)
    (ha : M ≤ A) (hb : M ≤ B)
    (ha2 : A = M ∨ 3*M ≤ 2*A) (hb2 : B = M ∨ 3*M ≤ 2*B)
    (hs : A+B ≤ M+2*E) : A = M ∨ B = M := by
  omega

theorem simple_b_deficit (D d E z : ℤ)
    (_hD : 0 < D) (_hd : 0 < d) (he : E = 0) (hz : z = 0)
    (h : 2*D = d-2*E+z) : 2*D = d := by
  omega

theorem repeated_b_deficit (D d E z : ℤ)
    (hD : 0 < D) (_hd : 0 < d) (he : 2*E = d)
    (hz : z = 0 ∨ 2*z = d) (h : 2*D = d-2*E+z) : 4*D = d := by
  omega

theorem typeA_cancellations (M D E c V : ℤ)
    (_hm : 0 < M) (_hd : 0 < D) (he : 0 < E) (hv : V < 2*M)
    (hv' : V = 2*M-c) (he' : E = D-c)
    (hc : c = 0 ∨ 2*c = D ∨ c = D) :
    2*E = D ∧ 2*(2*M-V) = D := by
  omega

#print axioms split_reconstruction
#print axioms split_contraction
#print axioms projection_excess
#print axioms typeA_both_minimal
#print axioms minimalW_one_minimal
#print axioms simple_b_deficit
#print axioms repeated_b_deficit
#print axioms typeA_cancellations

end GapsVerification
