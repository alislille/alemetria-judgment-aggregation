module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.NormNum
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
end GapsVerification

namespace Miyashita
open Finset
universe u v
variable {W : Type u} [Fintype W] [DecidableEq W]
variable {T : Type v} [LinearOrder T] [BoundedOrder T]


inductive Protocol (W : Type u) where
  | direct : Finset W → Protocol W
  | dual : Finset W → Protocol W
  | conj : Protocol W → Protocol W → Protocol W
  | disj : Protocol W → Protocol W → Protocol W

def sem : Protocol W → Finset W
  | .direct E | .dual E => E
  | .conj P Q => sem P ∩ sem Q
  | .disj P Q => sem P ∪ sem Q

def value (A D : Finset W → T) : Protocol W → T
  | .direct E => A E
  | .dual E => D E
  | .conj P Q => min (value A D P) (value A D Q)
  | .disj P Q => max (value A D P) (value A D Q)

def lower (A D : Finset W → T) (F : Finset W) : T :=
  F.sup fun w => min (A {w}) (D {w})
def upper (A D : Finset W → T) (F : Finset W) : T :=
  Fᶜ.inf fun w => max (A {w}ᶜ) (D {w}ᶜ)

theorem bounds (A D : Finset W → T) (hA : Monotone A) (hD : Monotone D)
    (F : Finset W) (P : Protocol W) (h : sem P = F) :
    lower A D F ≤ value A D P ∧ value A D P ≤ upper A D F := by sorry
private def lowAtom (w : W) : Protocol W := .conj (.direct {w}) (.dual {w})
private def highAtom (w : W) : Protocol W := .disj (.direct {w}ᶜ) (.dual {w}ᶜ)

omit [Fintype W] in
theorem lower_attained (A D : Finset W → T) (F : Finset W) (h : F.Nonempty) :
    ∃ P : Protocol W, sem P = F ∧ value A D P = lower A D F := by sorry
theorem upper_attained (A D : Finset W → T) (F : Finset W) (h : Fᶜ.Nonempty) :
    ∃ P : Protocol W, sem P = F ∧ value A D P = upper A D F := by sorry
def voteScores (A D : Finset W → T) : Set T :=
  {z | (∃ E, A E = z) ∨ (∃ E, D E = z)}

theorem exact_range (A D : Finset W → T) (hA : Monotone A) (hD : Monotone D)
    (F : Finset W) (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) (z : T) :
    (∃ P : Protocol W, sem P = F ∧ value A D P = z) ↔
      z ∈ voteScores A D ∧ lower A D F ≤ z ∧ z ≤ upper A D F := by sorry
end Miyashita
namespace Miyashita
open Finset
universe u v
variable {W : Type u} [Fintype W] [DecidableEq W]
variable {T : Type v} [LinearOrder T] [BoundedOrder T]

inductive Raw (W : Type u) where
  | vote : Finset W → Raw W
  | conj : Raw W → Raw W → Raw W
  | disj : Raw W → Raw W → Raw W
  | neg : Raw W → Raw W

def rawSem : Raw W → Finset W
  | .vote E => E
  | .conj P Q => rawSem P ∩ rawSem Q
  | .disj P Q => rawSem P ∪ rawSem Q
  | .neg P => (rawSem P)ᶜ

def rawValue (A : Finset W → T) (N : T → T) : Raw W → T
  | .vote E => A E
  | .conj P Q => min (rawValue A N P) (rawValue A N Q)
  | .disj P Q => max (rawValue A N P) (rawValue A N Q)
  | .neg P => N (rawValue A N P)

def dualVote (A : Finset W → T) (N : T → T) (E : Finset W) := N (A Eᶜ)

def normalize : Raw W → Bool → Protocol W
  | .vote E, false => .direct E
  | .vote E, true => .dual Eᶜ
  | .conj P Q, false => .conj (normalize P false) (normalize Q false)
  | .conj P Q, true => .disj (normalize P true) (normalize Q true)
  | .disj P Q, false => .disj (normalize P false) (normalize Q false)
  | .disj P Q, true => .conj (normalize P true) (normalize Q true)
  | .neg P, b => normalize P (!b)

def denormalize : Protocol W → Raw W
  | .direct E => .vote E
  | .dual E => .neg (.vote Eᶜ)
  | .conj P Q => .conj (denormalize P) (denormalize Q)
  | .disj P Q => .disj (denormalize P) (denormalize Q)

theorem full_exact_range (A : Finset W → T) (N : T → T) (hA : Monotone A)
    (hN : Antitone N) (hNN : Function.Involutive N) (F : Finset W)
    (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) (z : T) :
    (∃ P : Raw W, rawSem P = F ∧ rawValue A N P = z) ↔
      z ∈ voteScores A (dualVote A N) ∧ lower A (dualVote A N) F ≤ z ∧
        z ≤ upper A (dualVote A N) F := by sorry
inductive Direct (W : Type u) where
  | vote : Finset W → Direct W
  | conj : Direct W → Direct W → Direct W
  | disj : Direct W → Direct W → Direct W

def directSem : Direct W → Finset W
  | .vote E => E
  | .conj P Q => directSem P ∩ directSem Q
  | .disj P Q => directSem P ∪ directSem Q

def directValue (A : Finset W → T) : Direct W → T
  | .vote E => A E
  | .conj P Q => min (directValue A P) (directValue A Q)
  | .disj P Q => max (directValue A P) (directValue A Q)

def eraseDual : Protocol W → Direct W
  | .direct E | .dual E => .vote E
  | .conj P Q => .conj (eraseDual P) (eraseDual Q)
  | .disj P Q => .disj (eraseDual P) (eraseDual Q)

def embedDirect : Direct W → Protocol W
  | .vote E => .direct E
  | .conj P Q => .conj (embedDirect P) (embedDirect Q)
  | .disj P Q => .disj (embedDirect P) (embedDirect Q)

theorem direct_exact_range (A : Finset W → T) (hA : Monotone A) (F : Finset W)
    (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) (z : T) :
    (∃ P : Direct W, directSem P = F ∧ directValue A P = z) ↔
      (∃ E, A E = z) ∧ lower A A F ≤ z ∧ z ≤ upper A A F := by sorry
end Miyashita
namespace Miyashita
open Finset
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

def total (c : W → ℕ) : ℕ := ∑ w, c w
def count (c : W → ℕ) (E : Finset W) : ℕ := ∑ w ∈ E, c w
def majority (c : W → ℕ) (E : Finset W) : Bool :=
  decide (total c < 2 * count c E)
def dominant (c : W → ℕ) (w : W) : Prop := total c < 2 * c w
def stable (c : W → ℕ) (F : Finset W) : Prop :=
  ∀ P Q : Protocol W, sem P = F → sem Q = F →
    value (majority c) (majority c) P = value (majority c) (majority c) Q

theorem vote_self_dual (c : W → ℕ) (q : ℕ) (hN : total c = 2*q - 1)
    (hq : 0 < q) (E : Finset W) :
    !(majority c Eᶜ) = majority c E := by sorry
theorem no_dominant_both (c : W → ℕ) (q : ℕ) (hN : total c = 2*q-1)
    (hq : 0 < q) (h : ∀ w, ¬ dominant c w) (F : Finset W)
    (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    (∃ P : Protocol W, sem P = F ∧ value (majority c) (majority c) P = false) ∧
    (∃ P : Protocol W, sem P = F ∧ value (majority c) (majority c) P = true) := by sorry
theorem stable_iff_dominant (c : W → ℕ) (q : ℕ) (hN : total c = 2*q-1)
    (hq : 0 < q) (F : Finset W) (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    stable c F ↔ ∃ w, dominant c w := by sorry
end Miyashita
namespace Miyashita
open Finset
universe u

abbrev World (m : ℕ) := Fin m → Bool
def cylinder {m : ℕ} (S : Finset (Fin m)) (x : World m) :
    Finset (World m) := univ.filter (fun w => ∀ i ∈ S, w i = x i)

def sameMarginals {m : ℕ} (t : ℕ) (p q : World m → ℕ) : Prop :=
  ∀ (S : Finset (Fin m)), S.card ≤ t → ∀ x, count p (cylinder S x) = count q (cylinder S x)

def disjointProfiles {W : Type u} (p q : W → ℕ) : Prop :=
  ∀ w, p w = 0 ∨ q w = 0

def pad {W : Type u} [DecidableEq W] (c : W → ℕ) (w : W) (k : ℕ) (x : W) :=
  c x + if x = w then k else 0

def remainder {W : Type u} [Fintype W] (p q : W → ℕ) : ℕ :=
  ∑ w, (p w - q w)

variable {W : Type u} [Fintype W] [DecidableEq W]

theorem reverse_realization {m t V : ℕ} (ht : 1 ≤ t) (hV : 0 < V)
    (p q : World m → ℕ) (hp : total p = V) (hq : total q = V)
    (hd : disjointProfiles p q) (hm : sameMarginals t p q) :
    ∃ P Q : World m → ℕ,
      total P = 2*V-1 ∧ total Q = 2*V-1 ∧ sameMarginals t P Q ∧
      remainder P Q = V ∧ remainder Q P = V ∧
      (∃ w, dominant P w) ∧ (∀ w, ¬ dominant Q w) ∧
      ∀ F : Finset (World m), F.Nonempty → Fᶜ.Nonempty →
        stable P F ∧ ¬ stable Q F := by sorry
end Miyashita

namespace Miyashita
open Finset
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

def positivePart {W : Type u} (p q : W → ℕ) (w : W) := p w - q w

def ExchangeExists (m t V : ℕ) : Prop :=
  ∃ p q : World m → ℕ, total p = V ∧ total q = V ∧
    disjointProfiles p q ∧ sameMarginals t p q

def StabilityChangeExists (m t V : ℕ) : Prop :=
  ∃ P Q : World m → ℕ, ∃ n : ℕ, 0 < n ∧
    total P = 2*n-1 ∧ total Q = 2*n-1 ∧ sameMarginals t P Q ∧
    remainder P Q = V ∧
    ∀ F : Finset (World m), F.Nonempty → Fᶜ.Nonempty →
      stable P F ∧ ¬ stable Q F


theorem spectrum_equivalence (m t V : ℕ) (ht : 1 ≤ t) (hV : 0 < V) :
    ExchangeExists m t V ↔ StabilityChangeExists m t V := by sorry
end Miyashita

namespace Miyashita
open Finset
def majorityRange {W : Type*} [Fintype W] [DecidableEq W]
    (c : W → ℕ) (F : Finset W) : Set Bool :=
  {z | ∃ P : Protocol W, sem P = F ∧ value (majority c) (majority c) P = z}

theorem range_difference_iff_stability_difference {m t n : ℕ} (ht : 1 ≤ t)
    (hn : 0 < n) (P Q : World m → ℕ) (hP : total P = 2*n-1)
    (hQ : total Q = 2*n-1) (hm : sameMarginals t P Q)
    (F : Finset (World m)) (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    majorityRange P F ≠ majorityRange Q F ↔ stable P F ≠ stable Q F := by sorry
end Miyashita
namespace Miyashita
open Finset
def w000 : World 3 := fun _ => false
def w011 : World 3 := fun i => if i = 0 then false else if i = 1 then true else true
def w101 : World 3 := fun i => if i = 0 then true else if i = 1 then false else true
def w110 : World 3 := fun i => if i = 0 then true else if i = 1 then true else false
def pExample (w : World 3) : ℕ :=
  if w = w000 then 4 else if w = w011 ∨ w = w101 ∨ w = w110 then 1 else 0
def w001 : World 3 := fun i => if i = 0 then false else if i = 1 then false else true
def w010 : World 3 := fun i => if i = 0 then false else if i = 1 then true else false
def w100 : World 3 := fun i => if i = 0 then true else if i = 1 then false else false
def w111 : World 3 := fun i => if i = 0 then true else if i = 1 then true else true
def qExample (w : World 3) : ℕ :=
  if w = w000 then 3 else if w = w001 ∨ w = w010 ∨ w = w100 ∨ w = w111 then 1 else 0
def fExample : Finset (World 3) :=
  univ.filter (fun w => (w 0 && w 1) || (!w 1 && w 2))
end Miyashita
namespace Miyashita
open Finset
end Miyashita

namespace Miyashita
open Finset
open GapsVerification

def difference {m : ℕ} (p q : World m → ℕ) (w : World m) : ℤ :=
  (p w : ℤ) - (q w : ℤ)

end Miyashita
namespace Miyashita
theorem gaps_unconditional (m t V : ℕ)
    (ht : 1 ≤ t) (hV : 0 < V) (hsmall : V < 2^(t+1))
    (hs : StabilityChangeExists m t V) :
    ∃ j ≤ t, V = 2^(t+1) - 2^j := by sorry
end Miyashita
