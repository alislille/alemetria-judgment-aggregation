module

public import GapsReduction

@[expose] public section
namespace GapsVerification
section
variable {n k : ℕ} {W : Finset (Cube n)} {u : Cube n}

def rmOverlap (W : Finset (Cube n)) (v : Cube n) := (W ∩ rmShift v W).card

lemma rm_add_flip (u v x : Cube n) : flip v (flip u x) = flip (flip u v) x := by
  funext i; unfold flip; cases x i <;> cases u i <;> cases v i <;> rfl

lemma rm_comm (u v : Cube n) : flip u v = flip v u := by
  funext i; unfold flip; cases u i <;> cases v i <;> rfl

lemma rm_overlap_per (h : toZMod u ∈ rmPeriods W) : rmOverlap W u = W.card := by
  have he : rmShift u W = W := Finset.ext fun x =>
    (rmShift_mem u x W).trans (((rmPeriods_iff _ _).mpr h x).symm)
  simp [rmOverlap,he]

lemma rm_bound (hk : k ≤ n) (hm : InRM (n-k) n W) (h : toZMod u ∉ rmPeriods W) :
    2^k + rmOverlap W u ≤ W.card := by
  apply rmShift_small_inter hk hm
  intro e
  exact h ((rmPeriods_iff W u).mp (fun x => by rw [←rmShift_mem,←e]))

lemma rm_shift_sum (h : rmOverlap W u = 0) (v : Cube n) :
    rmOverlap (symmDiff W (rmShift u W)) v = 2*(rmOverlap W v + rmOverlap W (flip u v)) := by
  have hd : Disjoint W (rmShift u W) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
  have he : symmDiff W (rmShift u W) = W ∪ rmShift u W := by
    ext x
    have h' : x ∈ W → x ∉ rmShift u W := fun hx => Finset.disjoint_left.mp hd hx
    rw [Finset.mem_symmDiff,Finset.mem_union]; tauto
  have hv : Disjoint (rmShift v W) (rmShift v (rmShift u W)) := by
    rw [Finset.disjoint_left]; intro x a b
    exact Finset.disjoint_left.mp hd ((rmShift_mem _ _ _).mp a) ((rmShift_mem _ _ _).mp b)
  have pair (X A B : Finset (Cube n)) (h' : Disjoint A B) :
      (X ∩ (A ∪ B)).card = (X ∩ A).card + (X ∩ B).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (h'.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have es : rmShift v (W ∪ rmShift u W) = rmShift v W ∪ rmShift v (rmShift u W) := by
    ext; simp [rmShift_mem]
  have hs (A B : Finset (Cube n)) : (rmShift u A ∩ rmShift u B).card = (A ∩ B).card := by
    rw [← rmShift_inter,rmShift_card]
  have hx : rmShift v (rmShift u W) = rmShift u (rmShift v W) := by
    rw [rmShift_twice,rmShift_twice,rm_comm v u]
  have hy : (rmShift u W ∩ rmShift v W).card = (W ∩ rmShift u (rmShift v W)).card := by
    rw [←rmShift_card u (rmShift u W ∩ rmShift v W),rmShift_inter,rmShift_invol]
  unfold rmOverlap
  rw [he,es,Finset.inter_comm,pair _ _ _ hd,Finset.inter_comm _ W,Finset.inter_comm _ (rmShift u W),
    pair _ _ _ hv,pair _ _ _ hv,hx,hs,hy,rmShift_twice]
  omega

lemma rm_shift_card (h : rmOverlap W u = 0) :
    (symmDiff W (rmShift u W)).card = 2*W.card := by
  have t := symmDiff_card_eq W (rmShift u W)
  unfold rmOverlap at h
  rw [h,rmShift_card] at t; omega

lemma rm_shift_period_iff (hk : k ≤ n) (hm : InRM (n-k) n W) (hlt : W.card < 2^(k+1))
    (h : rmOverlap W u = 0) (v : Cube n) :
    toZMod v ∈ rmPeriods (symmDiff W (rmShift u W)) ↔
      toZMod v ∈ rmPeriods W ∨ toZMod (flip u v) ∈ rmPeriods W := by
  constructor
  · intro hp
    have e := rm_overlap_per (W := symmDiff W (rmShift u W)) (u := v) hp
    rw [rm_shift_sum h,rm_shift_card h] at e
    by_contra! hn
    have a := rm_bound hk hm hn.1
    have b := rm_bound hk hm hn.2
    rw [pow_succ] at hlt
    omega
  · intro hp
    rw [←rmPeriods_iff]
    intro x
    simp only [Finset.mem_symmDiff,rmShift_mem]
    have hel : flip u (flip v x) = flip v (flip u x) := by rw [rm_add_flip,rm_comm v u,←rm_add_flip]
    rw [hel]
    rcases hp with hp|hp
    · have hh := (rmPeriods_iff _ _).mpr hp
      rw [←hh,←hh]
    · have hh := (rmPeriods_iff _ _).mpr hp
      have a := hh x
      have b := hh (flip u x)
      rw [←rm_add_flip] at a
      rw [←rm_add_flip,flip_flip] at b
      tauto

lemma rm_shift_rank (hk : k ≤ n) (hm : InRM (n-k) n W) (hlt : W.card < 2^(k+1))
    (h : rmOverlap W u = 0) :
    Module.finrank (ZMod 2) (rmPeriods (symmDiff W (rmShift u W))) ≤
      Module.finrank (ZMod 2) (rmPeriods W)+1 := by
  let A := rmDirs (rmPeriods W)
  have he : rmDirs (rmPeriods (symmDiff W (rmShift u W))) = A ∪ rmShift u A := by
    ext v
    rw [rmDirs_mem,rm_shift_period_iff hk hm hlt h,Finset.mem_union,rmShift_mem]
    simp [A,rmDirs_mem]
  have le := Finset.card_union_le A (rmShift u A)
  rw [←he,rmShift_card,rmDirs_card,←two_mul,mul_comm] at le
  unfold A at le
  rw [rmDirs_card,←pow_succ] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
end

-- AXIOMS
#print axioms rm_add_flip
#print axioms rm_comm
#print axioms rm_overlap_per
#print axioms rm_bound
#print axioms rm_shift_sum
#print axioms rm_shift_card
#print axioms rm_shift_period_iff
#print axioms rm_shift_rank
end GapsVerification
