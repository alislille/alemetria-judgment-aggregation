module

public import Miyashita

@[expose] public section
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

theorem normalize_sem (P : Raw W) (b : Bool) :
    sem (normalize P b) = if b then (rawSem P)ᶜ else rawSem P := by
  induction P generalizing b with
  | vote E => cases b <;> rfl
  | conj P Q iP iQ => cases b <;> simp [normalize, sem, rawSem, iP,iQ,Finset.compl_inter]
  | disj P Q iP iQ => cases b <;> simp [normalize, sem, rawSem, iP,iQ,Finset.compl_union]
  | neg P iP => cases b <;> simp [normalize,rawSem,iP]

omit [BoundedOrder T] in
private theorem neg_min (N : T → T) (hN : Antitone N) (a b : T) :
    N (min a b) = max (N a) (N b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_left (hN h)]
  · rw [min_eq_right h,max_eq_right (hN h)]

omit [BoundedOrder T] in
private theorem neg_max (N : T → T) (hN : Antitone N) (a b : T) :
    N (max a b) = min (N a) (N b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,min_eq_right (hN h)]
  · rw [max_eq_left h,min_eq_left (hN h)]

omit [BoundedOrder T] in
theorem normalize_value (A : Finset W → T) (N : T → T) (hN : Antitone N)
    (hNN : Function.Involutive N) (P : Raw W) (b : Bool) :
    value A (dualVote A N) (normalize P b) =
      if b then N (rawValue A N P) else rawValue A N P := by
  induction P generalizing b with
  | vote E => cases b <;> simp [normalize,value,rawValue,dualVote]
  | conj P Q iP iQ =>
    cases b <;> simp [normalize,value,rawValue,iP,iQ,neg_min N hN]
  | disj P Q iP iQ =>
    cases b <;> simp [normalize,value,rawValue,iP,iQ,neg_max N hN]
  | neg P iP =>
    cases b <;> simp [normalize,rawValue,iP,hNN _]

def denormalize : Protocol W → Raw W
  | .direct E => .vote E
  | .dual E => .neg (.vote Eᶜ)
  | .conj P Q => .conj (denormalize P) (denormalize Q)
  | .disj P Q => .disj (denormalize P) (denormalize Q)

theorem denormalize_sem (P : Protocol W) : rawSem (denormalize P) = sem P := by
  induction P <;> simp_all [denormalize,rawSem,sem]

omit [BoundedOrder T] in
theorem denormalize_value (A : Finset W → T) (N : T → T) (P : Protocol W) :
    rawValue A N (denormalize P) = value A (dualVote A N) P := by
  induction P <;> simp_all [denormalize,rawValue,value,dualVote]

omit [LinearOrder T] [BoundedOrder T] in
theorem dualVote_mono [Preorder T] (A : Finset W → T) (N : T → T)
    (hA : Monotone A) (hN : Antitone N) : Monotone (dualVote A N) := by
  intro E F h
  exact hN (hA (Finset.compl_subset_compl.mpr h))

/-- Theorem 1 and exact set of attained evaluations, for arbitrary nested
negation, under the semantic protocol class in RESEARCH.md. -/
theorem full_exact_range (A : Finset W → T) (N : T → T) (hA : Monotone A)
    (hN : Antitone N) (hNN : Function.Involutive N) (F : Finset W)
    (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) (z : T) :
    (∃ P : Raw W, rawSem P = F ∧ rawValue A N P = z) ↔
      z ∈ voteScores A (dualVote A N) ∧ lower A (dualVote A N) F ≤ z ∧
        z ≤ upper A (dualVote A N) F := by
  rw [← exact_range A (dualVote A N) hA (dualVote_mono A N hA hN) F hF hFc]
  constructor
  · rintro ⟨P,hP,hval⟩
    refine ⟨normalize P false, ?_, ?_⟩
    · simpa [hP] using normalize_sem P false
    · simpa [hval] using normalize_value A N hN hNN P false
  · rintro ⟨P,hP,hval⟩
    exact ⟨denormalize P,(denormalize_sem P).trans hP,
      (denormalize_value A N P).trans hval⟩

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

omit [Fintype W] in
theorem erase_sem (P : Protocol W) : directSem (eraseDual P) = sem P := by
  induction P <;> simp_all [eraseDual,directSem,sem]

omit [Fintype W] in
theorem embed_sem (P : Direct W) : sem (embedDirect P) = directSem P := by
  induction P <;> simp_all [embedDirect,directSem,sem]

omit [Fintype W] [DecidableEq W] [BoundedOrder T] in
theorem erase_val (A : Finset W → T) (P : Protocol W) :
    directValue A (eraseDual P) = value A A P := by
  induction P <;> simp_all [eraseDual,directValue,value]

omit [Fintype W] [DecidableEq W] [BoundedOrder T] in
theorem embed_val (A : Finset W → T) (P : Direct W) :
    value A A (embedDirect P) = directValue A P := by
  induction P <;> simp_all [embedDirect,directValue,value]

theorem direct_exact_range (A : Finset W → T) (hA : Monotone A) (F : Finset W)
    (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) (z : T) :
    (∃ P : Direct W, directSem P = F ∧ directValue A P = z) ↔
      (∃ E, A E = z) ∧ lower A A F ≤ z ∧ z ≤ upper A A F := by
  have heq : (∃ P : Direct W, directSem P = F ∧ directValue A P = z) ↔
      (∃ P : Protocol W, sem P = F ∧ value A A P = z) := by
    constructor
    · rintro ⟨P,hP,hv⟩
      exact ⟨embedDirect P,(embed_sem P).trans hP,(embed_val A P).trans hv⟩
    · rintro ⟨P,hP,hv⟩
      exact ⟨eraseDual P,(erase_sem P).trans hP,(erase_val A P).trans hv⟩
  rw [heq,exact_range A A hA hA F hF hFc]
  simp [voteScores]

#print axioms full_exact_range
#print axioms direct_exact_range
end Miyashita
