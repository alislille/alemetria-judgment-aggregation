module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Miyashita
open Finset
universe u v
variable {W : Type u} [Fintype W] [DecidableEq W]
variable {T : Type v} [LinearOrder T] [BoundedOrder T]

/-- Every leaf denotes an arbitrary Boolean event; dual leaves represent
post-vote negation of the vote on the complementary event. -/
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

omit [Fintype W] [BoundedOrder T] in
theorem point_lower (A D : Finset W → T) (hA : Monotone A) (hD : Monotone D)
    (w : W) (P : Protocol W) (hw : w ∈ sem P) :
    min (A {w}) (D {w}) ≤ value A D P := by
  induction P with
  | direct E =>
    exact (min_le_left _ _).trans (hA (singleton_subset_iff.mpr hw))
  | dual E =>
    exact (min_le_right _ _).trans (hD (singleton_subset_iff.mpr hw))
  | conj P Q iP iQ =>
    change w ∈ sem P ∩ sem Q at hw
    exact le_min (iP (mem_inter.mp hw).1) (iQ (mem_inter.mp hw).2)
  | disj P Q iP iQ =>
    change w ∈ sem P ∪ sem Q at hw
    rcases mem_union.mp hw with h | h
    · exact (iP h).trans (le_max_left _ _)
    · exact (iQ h).trans (le_max_right _ _)

omit [BoundedOrder T] in
theorem point_upper (A D : Finset W → T) (hA : Monotone A) (hD : Monotone D)
    (w : W) (P : Protocol W) (hw : w ∉ sem P) :
    value A D P ≤ max (A {w}ᶜ) (D {w}ᶜ) := by
  induction P with
  | direct E =>
    have h : E ⊆ ({w} : Finset W)ᶜ := by
      intro x hx
      simp only [mem_compl, mem_singleton]
      intro e
      subst x
      exact hw hx
    exact (hA h).trans (le_max_left _ _)
  | dual E =>
    have h : E ⊆ ({w} : Finset W)ᶜ := by
      intro x hx
      simp only [mem_compl, mem_singleton]
      intro e
      subst x
      exact hw hx
    exact (hD h).trans (le_max_right _ _)
  | conj P Q iP iQ =>
    change w ∉ sem P ∩ sem Q at hw
    by_cases h : w ∈ sem P
    · have hq : w ∉ sem Q := fun hq => hw (mem_inter.mpr ⟨h,hq⟩)
      exact (min_le_right _ _).trans (iQ hq)
    · exact (min_le_left _ _).trans (iP h)
  | disj P Q iP iQ =>
    change w ∉ sem P ∪ sem Q at hw
    exact max_le (iP (fun h => hw (mem_union_left _ h)))
      (iQ (fun h => hw (mem_union_right _ h)))

theorem bounds (A D : Finset W → T) (hA : Monotone A) (hD : Monotone D)
    (F : Finset W) (P : Protocol W) (h : sem P = F) :
    lower A D F ≤ value A D P ∧ value A D P ≤ upper A D F := by
  constructor
  · apply Finset.sup_le_iff.mpr
    intro w hw
    exact point_lower A D hA hD w P (h ▸ hw)
  · apply Finset.le_inf_iff.mpr
    intro w hw
    exact point_upper A D hA hD w P (by simpa [h] using hw)

private def lowAtom (w : W) : Protocol W := .conj (.direct {w}) (.dual {w})
private def highAtom (w : W) : Protocol W := .disj (.direct {w}ᶜ) (.dual {w}ᶜ)

omit [Fintype W] in
theorem lower_attained (A D : Finset W → T) (F : Finset W) (h : F.Nonempty) :
    ∃ P : Protocol W, sem P = F ∧ value A D P = lower A D F := by
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty h).elim
  | @insert w s hws ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨P,hP,hval⟩ := ih hs
      refine ⟨.disj (lowAtom w) P, ?_, ?_⟩
      · simp [sem, lowAtom, hP]
      · simp [value, lowAtom, lower, hval, Finset.sup_insert]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨lowAtom w, by simp [lowAtom,sem], by simp [lowAtom,value,lower]⟩

private theorem upper_on (A D : Finset W → T) (S : Finset W) (h : S.Nonempty) :
    ∃ P : Protocol W, sem P = Sᶜ ∧
      value A D P = S.inf (fun w => max (A {w}ᶜ) (D {w}ᶜ)) := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty h).elim
  | @insert w s hws ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨P,hP,hval⟩ := ih hs
      refine ⟨.conj (highAtom w) P, ?_, ?_⟩
      · ext x
        simp [sem, highAtom, hP]
      · simp [value, highAtom, hval, Finset.inf_insert]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨highAtom w, by simp [highAtom,sem], by simp [highAtom,value]⟩

theorem upper_attained (A D : Finset W → T) (F : Finset W) (h : Fᶜ.Nonempty) :
    ∃ P : Protocol W, sem P = F ∧ value A D P = upper A D F := by
  obtain ⟨P,hP,hval⟩ := upper_on A D Fᶜ h
  exact ⟨P,by simpa using hP,hval⟩

/-- All scores that occur as direct or dual votes. -/
def voteScores (A D : Finset W → T) : Set T :=
  {z | (∃ E, A E = z) ∨ (∃ E, D E = z)}

omit [Fintype W] [DecidableEq W] [BoundedOrder T] in
theorem value_is_vote (A D : Finset W → T) (P : Protocol W) :
    value A D P ∈ voteScores A D := by
  induction P with
  | direct E => exact Or.inl ⟨E,rfl⟩
  | dual E => exact Or.inr ⟨E,rfl⟩
  | conj P Q iP iQ =>
    change min (value A D P) (value A D Q) ∈ _
    by_cases h : value A D P ≤ value A D Q
    · simpa [min_eq_left h] using iP
    · simpa [min_eq_right (le_of_not_ge h)] using iQ
  | disj P Q iP iQ =>
    change max (value A D P) (value A D Q) ∈ _
    by_cases h : value A D P ≤ value A D Q
    · simpa [max_eq_right h] using iQ
    · simpa [max_eq_left (le_of_not_ge h)] using iP

theorem exact_range (A D : Finset W → T) (hA : Monotone A) (hD : Monotone D)
    (F : Finset W) (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) (z : T) :
    (∃ P : Protocol W, sem P = F ∧ value A D P = z) ↔
      z ∈ voteScores A D ∧ lower A D F ≤ z ∧ z ≤ upper A D F := by
  constructor
  · rintro ⟨P,hP,rfl⟩
    exact ⟨value_is_vote A D P,(bounds A D hA hD F P hP).1,(bounds A D hA hD F P hP).2⟩
  · rintro ⟨hz,hl,hu⟩
    obtain ⟨L,hL,hLv⟩ := lower_attained A D F hF
    obtain ⟨U,hU,hUv⟩ := upper_attained A D F hFc
    have hex : ∃ Z : Protocol W, value A D Z = z := by
      rcases hz with ⟨E,hE⟩ | ⟨E,hE⟩
      · exact ⟨.direct E,hE⟩
      · exact ⟨.dual E,hE⟩
    obtain ⟨Z,hZ⟩ := hex
    refine ⟨.disj (.conj U Z) L, ?_, ?_⟩
    · simp [sem,hU,hL]
    · simp [value,hUv,hLv,hZ,min_eq_right hu,max_eq_left hl]

#print axioms bounds
#print axioms lower_attained
#print axioms upper_attained
#print axioms exact_range
end Miyashita
