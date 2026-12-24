module

public import RMPairs

@[expose] public section
namespace GapsVerification
section
variable {n k p l d : ℕ} {W : Finset (Cube n)}
    {a : RMVec n} {L : RMVec n →ₗ[ZMod 2] RMVec (p+1)}
    {b c : RMVec (p+1)}

lemma rm_slice_disjoint (h : b ≠ c) : Disjoint (rmSlice W a L b) (rmSlice W a L c) := by
  exact Finset.disjoint_left.mpr fun x hx hy =>
    h (((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2)

lemma rm_three_overlap (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0) (hbc : b ≠ c)
    {x y : Cube n} (hx : x ∈ rmSlice W a L b) (hy : y ∈ rmSlice W a L c) :
    rmOverlap (rmSlice W a L b ∪ rmSlice W a L c ∪ rmSlice W a L (b+c)) (flip x y) =
      2 * (rmSlice W a L b ∩ rmShift (flip x y) (rmSlice W a L c)).card := by
  let A := rmSlice W a L b
  let B := rmSlice W a L c
  let C := rmSlice W a L (b+c)
  let R := A ∪ B ∪ C
  let u := flip x y
  let F := fun z : Cube n => L (toZMod z - a)
  have h : L (toZMod u) = b+c := by
    have e : toZMod u = (toZMod x - a) - (toZMod y - a) := by
      rw [sub_sub_sub_cancel_right,zmod2_sub_eq_add,toZMod_flip,add_comm]
    rw [e,map_sub,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,zmod2_sub_eq_add]
  have hf (z) : F (flip u z) = F z + (b+c) := by
    unfold F
    rw [toZMod_flip,show toZMod z + toZMod u - a = toZMod z - a + toZMod u by abel,map_add,h]
  have sub : R ⊆ W := by
    exact Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have eq : R ∩ rmShift u R = (A ∩ rmShift u B) ∪ (B ∩ rmShift u A) := by
    ext z
    simp only [Finset.mem_union,Finset.mem_inter,rmShift_mem]
    constructor
    · rintro ⟨hz,hz'⟩
      have hw := sub hz'
      rcases Finset.mem_union.mp hz with hab|hc
      · rcases Finset.mem_union.mp hab with ha|hb
        · left
          refine ⟨ha,Finset.mem_filter.mpr ⟨hw,?_⟩⟩
          change F (flip u z) = c
          rw [hf,show F z = b from (Finset.mem_filter.mp ha).2,← add_assoc,zmod2_add_self,zero_add]
        · right
          refine ⟨hb,Finset.mem_filter.mpr ⟨hw,?_⟩⟩
          change F (flip u z) = b
          rw [hf,show F z = c from (Finset.mem_filter.mp hb).2,add_comm b c,
            ← add_assoc,zmod2_add_self,zero_add]
      · exfalso
        apply he _ hw
        change F (flip u z) = 0
        rw [hf,show F z = b+c from (Finset.mem_filter.mp hc).2,zmod2_add_self]
    · unfold R
      simp only [Finset.mem_union]
      tauto
  have hd : Disjoint (A ∩ rmShift u B) (B ∩ rmShift u A) :=
    Disjoint.mono (Finset.inter_subset_left) (Finset.inter_subset_left) (rm_slice_disjoint hbc)
  have hcard : (B ∩ rmShift u A).card = (A ∩ rmShift u B).card := by
    rw [← rmShift_card u (B ∩ rmShift u A),rmShift_inter,rmShift_invol,Finset.inter_comm]
  change (R ∩ rmShift u R).card = 2 * (A ∩ rmShift u B).card
  rw [eq,Finset.card_union_of_disjoint hd,hcard,two_mul]

lemma rm_pair_rank (hp : 0 < p) (hpk : p ≤ k) (hkn : k+2 ≤ n) (hm : InRM (n-k) n W)
    (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (ha : IsAffinePlane n (k-p) (rmSlice W a L b))
    (hb' : IsAffinePlane n (k-p) (rmSlice W a L c))
    (hd : d+1 ≤ k-p)
    (hw : (rmSlice W a L (b+c)).card + 2^(d+1) = 2*2^(k-p)) :
    Module.finrank (ZMod 2) (rmPeriods (rmSlice W a L b) ⊓ rmPeriods (rmSlice W a L c) :
      Submodule (ZMod 2) (RMVec n)) = d := by
  let A := rmSlice W a L b
  let B := rmSlice W a L c
  let C := rmSlice W a L (b+c)
  let R := A ∪ B ∪ C
  let s := Module.finrank (ZMod 2) (rmPeriods A ⊓ rmPeriods B : Submodule (ZMod 2) (RMVec n))
  have hA : A.card = 2^(k-p) := affine_plane_card ha
  have hB : B.card = 2^(k-p) := affine_plane_card hb'
  have hR : R.card + 2^(d+1) = 4*2^(k-p) := by
    have h₁ : b ≠ b+c := fun e => hc (add_left_cancel (e.symm.trans (add_zero b).symm))
    have h₂ : c ≠ b+c := fun e => hb (add_right_cancel (e.symm.trans (zero_add c).symm))
    have hdis : Disjoint (A ∪ B) C :=
      Finset.disjoint_union_left.mpr ⟨rm_slice_disjoint h₁,rm_slice_disjoint h₂⟩
    change C.card + _ = _ at hw
    unfold R
    rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint (rm_slice_disjoint hbc),hA,hB]
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hA]; positivity)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < B.card by rw [hB]; positivity)
  let u := flip x y
  have hI : (R ∩ rmShift u R).card = 2*2^s :=
    (rm_three_overlap he hbc hx hy).trans (congrArg (2 * ·) (rm_plane_cross ha hb' hx hy))
  have hs : 2^s ≤ 2^(k-p) := by
    rw [← hA,show 2^s = (A ∩ rmShift u B).card from (rm_plane_cross ha hb' hx hy).symm]
    exact Finset.card_le_card Finset.inter_subset_left
  have hdc : (2:ℕ)^(d+1) ≤ 2^(k-p) := Nat.pow_le_pow_right (by decide) hd
  let T := symmDiff R (rmShift u R)
  have hT : T.card + 2^(s+2) + 2^(d+2) = 2^(k-p+2+1) := by
    have e := symmDiff_card_eq R (rmShift u R)
    rw [hI,rmShift_card] at e
    change (symmDiff R (rmShift u R)).card + _ + _ = _
    rw [pow_succ _ (s+1),pow_succ _ s,pow_succ _ (d+1),pow_succ _ (k-p+2),
      pow_succ _ (k-p+1),pow_succ _ (k-p)]
    omega
  have hne : T.Nonempty := by
    apply Finset.card_pos.mp
    have pos : 0 < (2:ℕ)^(k-p) := by positivity
    rw [pow_succ _ (s+1),pow_succ _ s,pow_succ _ (d+1),pow_succ _ (k-p+2),
      pow_succ _ (k-p+1),pow_succ _ (k-p)] at hT
    omega
  have hr : InRM (n-(k-p+1)) n R := rm_three_code hp hpk (by omega) hm he hb hc hbc
  have ht : InRM (n-(k-p+2)) n T := rm_derivative_code (by omega : k-p+1 < n) hr u
  have hpos : 0 < (2:ℕ)^(d+2) := by positivity
  have spos : 0 < (2:ℕ)^(s+2) := by positivity
  have hl : T.card < 2^(k-p+2+1) := by omega
  obtain ⟨i,_,hi⟩ := rm_small_weight (by omega : k-p+2 ≤ n) hne ht hl
  have eq := rm_double_pow (show 2^(s+2) + 2^(d+2) = (2:ℕ)^i by omega)
  exact Nat.add_right_cancel eq
end

-- AXIOMS
#print axioms rm_slice_disjoint
#print axioms rm_three_overlap
#print axioms rm_pair_rank
end GapsVerification
