module

public import Majority

@[expose] public section
namespace Miyashita
open Finset
universe u

abbrev World (m : ℕ) := Fin m → Bool
def cylinder {m : ℕ} (S : Finset (Fin m)) (x : World m) :
    Finset (World m) := univ.filter (fun w => ∀ i ∈ S, w i = x i)

theorem mem_cylinder {m : ℕ} (S : Finset (Fin m)) (x w : World m) :
    w ∈ cylinder S x ↔ ∀ i ∈ S, w i = x i := by
  classical
  simp [cylinder]

def sameMarginals {m : ℕ} (t : ℕ) (p q : World m → ℕ) : Prop :=
  ∀ (S : Finset (Fin m)), S.card ≤ t → ∀ x, count p (cylinder S x) = count q (cylinder S x)

def disjointProfiles {W : Type u} (p q : W → ℕ) : Prop :=
  ∀ w, p w = 0 ∨ q w = 0

def pad {W : Type u} [DecidableEq W] (c : W → ℕ) (w : W) (k : ℕ) (x : W) :=
  c x + if x = w then k else 0

def remainder {W : Type u} [Fintype W] (p q : W → ℕ) : ℕ :=
  ∑ w, (p w - q w)

variable {W : Type u} [Fintype W] [DecidableEq W]

omit [Fintype W] in
theorem pad_count (c : W → ℕ) (w : W) (k : ℕ) (E : Finset W) :
    count (pad c w k) E = count c E + if w ∈ E then k else 0 := by
  unfold count pad
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem pad_total (c : W → ℕ) (w : W) (k : ℕ) : total (pad c w k) = total c + k := by
  simpa [count,total] using pad_count c w k (univ : Finset W)

theorem remainder_pad (p q : W → ℕ) (w : W) (k : ℕ) :
    remainder (pad p w k) (pad q w k) = remainder p q := by
  unfold remainder
  apply Finset.sum_congr rfl
  intro x hx
  unfold pad
  omega

omit [DecidableEq W] in
theorem remainder_disjoint (p q : W → ℕ) (h : disjointProfiles p q) :
    remainder p q = total p := by
  unfold remainder total
  apply Finset.sum_congr rfl
  intro x hx
  rcases h x with h0 | h0 <;> simp [h0]

omit [DecidableEq W] in
theorem remainder_zero_eq (p q : W → ℕ) (hN : total p = total q)
    (h : remainder p q = 0) : p = q := by
  have hh : ∀ w : W, p w - q w = 0 := by
    intro w
    exact (Finset.sum_eq_zero_iff.mp h) w (mem_univ w)
  have hle : ∀ w : W, p w ≤ q w := fun w => Nat.sub_eq_zero_iff_le.mp (hh w)
  have hsum : ∑ w, (q w - p w) = 0 := by
    have hr : ∑ w, ((q w - p w) + p w) = total q := by
      unfold total
      apply Finset.sum_congr rfl
      intro w hw
      exact Nat.sub_add_cancel (hle w)
    rw [Finset.sum_add_distrib] at hr
    change (∑ w, (q w - p w)) + total p = total q at hr
    omega
  funext w
  have hr := Finset.sum_eq_zero_iff.mp hsum w (mem_univ w)
  have hw := hle w
  omega

theorem pad_sameMarginals {m t : ℕ} (p q : World m → ℕ)
    (h : sameMarginals t p q) (w : World m) (k : ℕ) :
    sameMarginals t (pad p w k) (pad q w k) := by
  intro S hS x
  rw [pad_count,pad_count,h S hS x]

/-- If the q-profile is concentrated at one state z, equal first-order
marginals force every positive p-state to equal z. -/
theorem concentrated_same {m t : ℕ} (ht : 1 ≤ t) (p q : World m → ℕ)
    (h : sameMarginals t p q) (w z : World m)
    (hw : 0 < p w) (hz : total q ≤ q z) : w = z := by
  classical
  funext i
  by_contra hne
  let E := cylinder {i} w
  have hwE : w ∈ E := by simp [E,mem_cylinder]
  have hzE : z ∉ E := by
    simp [E,mem_cylinder]
    exact Ne.symm hne
  have hqz : count q ({z} : Finset (World m)) ≤ count q Eᶜ := by
    exact Finset.sum_le_sum_of_subset (singleton_subset_iff.mpr (mem_compl.mpr hzE))
  change (∑ x ∈ ({z} : Finset (World m)), q x) ≤ count q Eᶜ at hqz
  rw [Finset.sum_singleton] at hqz
  have hc := count_compl q E
  have heq : count q E = 0 := by omega
  have hP : count p ({w} : Finset (World m)) ≤ count p E :=
    Finset.sum_le_sum_of_subset (singleton_subset_iff.mpr hwE)
  change (∑ x ∈ ({w} : Finset (World m)), p x) ≤ count p E at hP
  rw [Finset.sum_singleton] at hP
  have he := h {i} (by simpa using ht) w
  change count p E = count q E at he
  omega

/-- RESEARCH.md theorem 2 in multiplicity form. All nonnegative parts of a
nonzero t-exchange of equal volume V, with disjoint supports. A single
construction works for every nontrivial collective question F. -/
theorem reverse_realization {m t V : ℕ} (ht : 1 ≤ t) (hV : 0 < V)
    (p q : World m → ℕ) (hp : total p = V) (hq : total q = V)
    (hd : disjointProfiles p q) (hm : sameMarginals t p q) :
    ∃ P Q : World m → ℕ,
      total P = 2*V-1 ∧ total Q = 2*V-1 ∧ sameMarginals t P Q ∧
      remainder P Q = V ∧ remainder Q P = V ∧
      (∃ w, dominant P w) ∧ (∀ w, ¬ dominant Q w) ∧
      ∀ F : Finset (World m), F.Nonempty → Fᶜ.Nonempty →
        stable P F ∧ ¬ stable Q F := by
  classical
  have hex : ∃ w, 0 < p w := by
    by_contra hn
    push Not at hn
    have hzero : total p = 0 := by
      unfold total
      exact Finset.sum_eq_zero_iff.mpr (fun x hx => by have := hn x; omega)
    omega
  obtain ⟨w,hw⟩ := hex
  let P := pad p w (V-1)
  let Q := pad q w (V-1)
  have hPt : total P = 2*V-1 := by dsimp [P]; rw [pad_total,hp]; omega
  have hQt : total Q = 2*V-1 := by dsimp [Q]; rw [pad_total,hq]; omega
  have hPd : dominant P w := by
    unfold dominant
    rw [hPt]
    simp [P,pad]
    omega
  have hQd : ∀ z, ¬ dominant Q z := by
    intro z hz
    unfold dominant at hz
    rw [hQt] at hz
    by_cases hzw : z = w
    · subst z
      have hqw : q w = 0 := by rcases hd w with h | h <;> omega
      simp [Q,pad,hqw] at hz
      omega
    · have hqz : V ≤ q z := by simp [Q,pad,hzw] at hz; omega
      exact hzw (concentrated_same ht p q hm w z hw (hq ▸ hqz)).symm
  have hrP : remainder P Q = V := by
    dsimp [P,Q]; rw [remainder_pad,remainder_disjoint p q hd,hp]
  have hrQ : remainder Q P = V := by
    dsimp [P,Q]; rw [remainder_pad,remainder_disjoint q p (fun x => (hd x).symm),hq]
  refine ⟨P,Q,hPt,hQt,pad_sameMarginals p q hm w (V-1),hrP,hrQ,⟨w,hPd⟩,hQd,?_⟩
  intro F hF hFc
  constructor
  · exact (stable_iff_dominant P V hPt hV F hF hFc).mpr ⟨w,hPd⟩
  · intro hs
    obtain ⟨z,hz⟩ := (stable_iff_dominant Q V hQt hV F hF hFc).mp hs
    exact hQd z hz

theorem different_range_positive {m : ℕ} (P Q : World m → ℕ)
    (hN : total P = total Q) (F : Finset (World m))
    (h : stable P F ≠ stable Q F) : 0 < remainder P Q := by
  by_contra hn
  have he : remainder P Q = 0 := by omega
  exact h (by rw [remainder_zero_eq P Q hN he])

#print axioms reverse_realization
#print axioms different_range_positive
end Miyashita

namespace Miyashita
open Finset
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

def positivePart {W : Type u} (p q : W → ℕ) (w : W) := p w - q w

omit [Fintype W] [DecidableEq W] in
theorem parts_disjoint (p q : W → ℕ) :
    disjointProfiles (positivePart p q) (positivePart q p) := by
  intro w
  unfold positivePart
  omega

omit [Fintype W] [DecidableEq W] in
theorem parts_count_balance (p q : W → ℕ) (E : Finset W) :
    count (positivePart p q) E + count q E =
      count (positivePart q p) E + count p E := by
  unfold count
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  unfold positivePart
  omega

omit [DecidableEq W] in
theorem parts_total_eq (p q : W → ℕ) (hN : total p = total q) :
    total (positivePart q p) = total (positivePart p q) := by
  have h := parts_count_balance p q (univ : Finset W)
  change total (positivePart p q) + total q =
    total (positivePart q p) + total p at h
  omega

theorem residual_sameMarginals {m t : ℕ} (p q : World m → ℕ)
    (h : sameMarginals t p q) :
    sameMarginals t (positivePart p q) (positivePart q p) := by
  intro S hs x
  have he := h S hs x
  have hb := parts_count_balance p q (cylinder S x)
  omega

def ExchangeExists (m t V : ℕ) : Prop :=
  ∃ p q : World m → ℕ, total p = V ∧ total q = V ∧
    disjointProfiles p q ∧ sameMarginals t p q

def StabilityChangeExists (m t V : ℕ) : Prop :=
  ∃ P Q : World m → ℕ, ∃ n : ℕ, 0 < n ∧
    total P = 2*n-1 ∧ total Q = 2*n-1 ∧ sameMarginals t P Q ∧
    remainder P Q = V ∧
    ∀ F : Finset (World m), F.Nonempty → Fᶜ.Nonempty →
      stable P F ∧ ¬ stable Q F

/-- Exact equality of possible residual volumes, allowing choice of odd
committee size. This is the sociological bridge, without assuming Gaps. -/
theorem spectrum_equivalence (m t V : ℕ) (ht : 1 ≤ t) (hV : 0 < V) :
    ExchangeExists m t V ↔ StabilityChangeExists m t V := by
  constructor
  · rintro ⟨p,q,hp,hq,hd,hm⟩
    obtain ⟨P,Q,hPt,hQt,hm',hrP,_,_,_,hs⟩ :=
      reverse_realization ht hV p q hp hq hd hm
    exact ⟨P,Q,V,hV,hPt,hQt,hm',hrP,hs⟩
  · rintro ⟨P,Q,n,hn,hPt,hQt,hm,hr,hs⟩
    have hN : total P = total Q := hPt.trans hQt.symm
    have hp : total (positivePart P Q) = V := hr
    exact ⟨positivePart P Q,positivePart Q P,hp,
      (parts_total_eq P Q hN).trans hp,parts_disjoint P Q,
      residual_sameMarginals P Q hm⟩

/-- Transfer of a separately proved small-volume Gaps classification.
The external classification is an explicit hypothesis, not a new axiom. -/
theorem gaps_transfer (m t V : ℕ) (ht : 1 ≤ t) (hV : 0 < V)
    (hsmall : V < 2^(t+1))
    (hGaps : ∀ v, 0 < v → v < 2^(t+1) → ExchangeExists m t v →
      ∃ j ≤ t, v = 2^(t+1) - 2^j)
    (hs : StabilityChangeExists m t V) :
    ∃ j ≤ t, V = 2^(t+1) - 2^j :=
  hGaps V hV hsmall ((spectrum_equivalence m t V ht hV).mpr hs)

/-- For any profiles with equal one-way marginals, two dominant states
cannot disagree. -/
theorem same_dominant_state {m t : ℕ} (ht : 1 ≤ t) (p q : World m → ℕ)
    (hN : total p = total q) (hm : sameMarginals t p q)
    (w z : World m) (hw : dominant p w) (hz : dominant q z) : w = z := by
  classical
  funext i
  by_contra hne
  let E := cylinder {i} w
  have hwE : w ∈ E := by simp [E,mem_cylinder]
  have hzE : z ∉ E := by simp [E,mem_cylinder]; exact Ne.symm hne
  have hp := majority_at p w hw E
  have hq := majority_at q z hz E
  rw [show decide (w ∈ E) = true by simp [hwE]] at hp
  rw [show decide (z ∈ E) = false by simp [hzE]] at hq
  have he := hm {i} (by simpa using ht) w
  change count p E = count q E at he
  have heq : majority p E = majority q E := by simp [majority,hN,he]
  rw [hp,hq] at heq
  contradiction

#print axioms spectrum_equivalence
#print axioms gaps_transfer
#print axioms same_dominant_state
end Miyashita

namespace Miyashita
open Finset
def majorityRange {W : Type*} [Fintype W] [DecidableEq W]
    (c : W → ℕ) (F : Finset W) : Set Bool :=
  {z | ∃ P : Protocol W, sem P = F ∧ value (majority c) (majority c) P = z}

theorem dominant_range {W : Type*} [Fintype W] [DecidableEq W]
    (c : W → ℕ) (w : W) (hw : dominant c w) (F : Finset W) :
    majorityRange c F = {decide (w ∈ F)} := by
  ext z
  constructor
  · rintro ⟨P,hP,hv⟩
    exact hv.symm.trans (dominant_invariant c w hw F P hP)
  · intro hz
    refine ⟨.direct F,rfl,?_⟩
    exact (majority_at c w hw F).trans hz.symm

theorem nondominant_range {W : Type*} [Fintype W] [DecidableEq W]
    (c : W → ℕ) (n : ℕ) (hn : 0 < n) (hN : total c = 2*n-1)
    (hc : ∀ w, ¬ dominant c w) (F : Finset W)
    (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    majorityRange c F = Set.univ := by
  ext z
  obtain ⟨hf,ht⟩ := no_dominant_both c n hN hn hc F hF hFc
  cases z
  · exact ⟨fun _ => trivial,fun _ => hf⟩
  · exact ⟨fun _ => trivial,fun _ => ht⟩

theorem ranges_differ_of_stability_diff {m n : ℕ} (hn : 0 < n)
    (P Q : World m → ℕ) (hP : total P = 2*n-1) (hQ : total Q = 2*n-1)
    (F : Finset (World m)) (hF : F.Nonempty) (hFc : Fᶜ.Nonempty)
    (hs : stable P F) (hu : ¬ stable Q F) :
    majorityRange P F ≠ majorityRange Q F := by
  obtain ⟨w,hw⟩ := (stable_iff_dominant P n hP hn F hF hFc).mp hs
  have hnQ : ∀ w, ¬ dominant Q w := by
    intro w h
    exact hu ((stable_iff_dominant Q n hQ hn F hF hFc).mpr ⟨w,h⟩)
  rw [dominant_range P w hw F,nondominant_range Q n hn hQ hnQ F hF hFc]
  intro he
  have hh : Bool.not (decide (w ∈ F)) ∈ ({decide (w ∈ F)} : Set Bool) := by
    rw [he]; trivial
  have heq : Bool.not (decide (w ∈ F)) = decide (w ∈ F) := hh
  cases h : decide (w ∈ F) <;> simp [h] at heq

theorem range_difference_iff_stability_difference {m t n : ℕ} (ht : 1 ≤ t)
    (hn : 0 < n) (P Q : World m → ℕ) (hP : total P = 2*n-1)
    (hQ : total Q = 2*n-1) (hm : sameMarginals t P Q)
    (F : Finset (World m)) (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    majorityRange P F ≠ majorityRange Q F ↔ stable P F ≠ stable Q F := by
  classical
  by_cases hp : stable P F <;> by_cases hq : stable Q F
  · obtain ⟨w,hw⟩ := (stable_iff_dominant P n hP hn F hF hFc).mp hp
    obtain ⟨z,hz⟩ := (stable_iff_dominant Q n hQ hn F hF hFc).mp hq
    have e := same_dominant_state ht P Q (hP.trans hQ.symm) hm w z hw hz
    subst z
    rw [dominant_range P w hw F,dominant_range Q w hz F]
    simp [hp,hq]
  · have hh := ranges_differ_of_stability_diff hn P Q hP hQ F hF hFc hp hq
    simp [hh,hp,hq]
  · have hh := ranges_differ_of_stability_diff hn Q P hQ hP F hF hFc hq hp
    simp [Ne.symm hh,hp,hq]
  · have hp' : ∀ w, ¬ dominant P w := by
      intro w hw
      exact hp ((stable_iff_dominant P n hP hn F hF hFc).mpr ⟨w,hw⟩)
    have hq' : ∀ w, ¬ dominant Q w := by
      intro w hw
      exact hq ((stable_iff_dominant Q n hQ hn F hF hFc).mpr ⟨w,hw⟩)
    rw [nondominant_range P n hn hP hp' F hF hFc,nondominant_range Q n hn hQ hq' F hF hFc]
    simp [hp,hq]

#print axioms range_difference_iff_stability_difference
end Miyashita
