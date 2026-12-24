module

public import Negation

@[expose] public section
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

theorem count_compl (c : W → ℕ) (E : Finset W) :
    count c E + count c Eᶜ = total c := Finset.sum_add_sum_compl E c

omit [DecidableEq W] in
theorem majority_mono (c : W → ℕ) : Monotone (majority c) := by
  intro E F h
  have hc : count c E ≤ count c F := Finset.sum_le_sum_of_subset h
  by_cases hE : total c < 2 * count c E
  · have hF : total c < 2 * count c F := by omega
    simp [majority,hE,hF]
  · simp [majority,hE]

theorem majority_at (c : W → ℕ) (w : W) (h : dominant c w) (E : Finset W) :
    majority c E = decide (w ∈ E) := by
  by_cases hw : w ∈ E
  · have hc : count c ({w} : Finset W) ≤ count c E :=
      Finset.sum_le_sum_of_subset (singleton_subset_iff.mpr hw)
    change (∑ x ∈ ({w} : Finset W), c x) ≤ count c E at hc
    rw [Finset.sum_singleton] at hc
    simp [majority, hw]
    unfold dominant at h
    omega
  · have hc : count c ({w} : Finset W) ≤ count c Eᶜ :=
      Finset.sum_le_sum_of_subset (singleton_subset_iff.mpr (mem_compl.mpr hw))
    change (∑ x ∈ ({w} : Finset W), c x) ≤ count c Eᶜ at hc
    rw [Finset.sum_singleton] at hc
    have hc' := count_compl c E
    simp [majority, hw]
    unfold dominant at h
    omega

omit [Fintype W] in
theorem value_point (w : W) (P : Protocol W) :
    value (fun E : Finset W => decide (w ∈ E))
      (fun E : Finset W => decide (w ∈ E)) P = decide (w ∈ sem P) := by
  induction P with
  | direct E => rfl
  | dual E => rfl
  | conj P Q iP iQ =>
    simp only [value,sem,iP,iQ,mem_inter]
    by_cases h : w ∈ sem P <;> by_cases k : w ∈ sem Q <;> simp [h,k]
  | disj P Q iP iQ =>
    simp only [value,sem,iP,iQ,mem_union]
    by_cases h : w ∈ sem P <;> by_cases k : w ∈ sem Q <;> simp [h,k]

theorem dominant_invariant (c : W → ℕ) (w : W) (h : dominant c w)
    (F : Finset W) (P : Protocol W) (hP : sem P = F) :
    value (majority c) (majority c) P = decide (w ∈ F) := by
  have heq : majority c = fun E => decide (w ∈ E) := funext (majority_at c w h)
  rw [heq,value_point,hP]

theorem vote_self_dual (c : W → ℕ) (q : ℕ) (hN : total c = 2*q - 1)
    (hq : 0 < q) (E : Finset W) :
    !(majority c Eᶜ) = majority c E := by
  have h := count_compl c E
  unfold majority
  by_cases he : total c < 2 * count c E <;> simp [he] <;> omega

theorem no_dominant_both (c : W → ℕ) (q : ℕ) (hN : total c = 2*q-1)
    (hq : 0 < q) (h : ∀ w, ¬ dominant c w) (F : Finset W)
    (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    (∃ P : Protocol W, sem P = F ∧ value (majority c) (majority c) P = false) ∧
    (∃ P : Protocol W, sem P = F ∧ value (majority c) (majority c) P = true) := by
  have hlo : lower (majority c) (majority c) F = false := by
    change F.sup (fun w => min (majority c {w}) (majority c {w})) = ⊥
    apply (Finset.sup_eq_bot_iff _ _).mpr
    intro w hw
    have hn := h w
    unfold dominant at hn
    simp [majority,count,hn]
  have hhi : upper (majority c) (majority c) F = true := by
    change Fᶜ.inf (fun w => max (majority c {w}ᶜ) (majority c {w}ᶜ)) = ⊤
    apply (Finset.inf_eq_top_iff _ _).mpr
    intro w hw
    have hn := h w
    unfold dominant at hn
    have hc := count_compl c ({w} : Finset W)
    simp [count] at hc
    have ht : total c < 2 * count c ({w} : Finset W)ᶜ := by
      unfold count
      omega
    simp [majority,ht]
  obtain ⟨P,hP,hval⟩ := lower_attained (majority c) (majority c) F hF
  obtain ⟨Q,hQ,hvalQ⟩ := upper_attained (majority c) (majority c) F hFc
  exact ⟨⟨P,hP,hval.trans hlo⟩,⟨Q,hQ,hvalQ.trans hhi⟩⟩

theorem stable_iff_dominant (c : W → ℕ) (q : ℕ) (hN : total c = 2*q-1)
    (hq : 0 < q) (F : Finset W) (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    stable c F ↔ ∃ w, dominant c w := by
  constructor
  · intro hs
    by_contra hn
    push Not at hn
    obtain ⟨⟨P,hP,hPv⟩,⟨Q,hQ,hQv⟩⟩ := no_dominant_both c q hN hq hn F hF hFc
    have he := hs P Q hP hQ
    rw [hPv,hQv] at he
    contradiction
  · rintro ⟨w,hw⟩ P Q hP hQ
    rw [dominant_invariant c w hw F P hP, dominant_invariant c w hw F Q hQ]

#print axioms dominant_invariant
#print axioms no_dominant_both
#print axioms stable_iff_dominant
#print axioms vote_self_dual
end Miyashita
