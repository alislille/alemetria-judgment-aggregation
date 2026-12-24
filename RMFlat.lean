module

public import RMWeights

@[expose] public section

namespace GapsVerification
section
variable {n k : ℕ} {W P : Finset (Cube n)}

lemma rm_flip_add (x y : Cube n) : flip (flip x y) x = y := by
  funext i; unfold flip; cases x i <;> cases y i <;> rfl

lemma rm_tz (v : RMVec n) : toZMod (ofZMod v) = v :=
  (cubeZModEquiv n).right_inv v

def rmPeriods (W : Finset (Cube n)) : Submodule (ZMod 2) (RMVec n) :=
  { carrier := {a | rmShift (ofZMod a) W = W}
    zero_mem' := by
      ext x
      have h : flip (ofZMod 0) x = x := by funext i; simp [flip,ofZMod,zmodToBool]
      rw [rmShift_mem,h]
    add_mem' := by
      intro a b ha hb
      have he : ofZMod (a+b) = flip (ofZMod b) (ofZMod a) := by
        apply toZMod_inj; rw [toZMod_flip,rm_tz,rm_tz,rm_tz]
      change rmShift (ofZMod a) W = W at ha
      change rmShift (ofZMod b) W = W at hb
      change rmShift (ofZMod (a+b)) W = W
      rw [he,←rmShift_twice,ha,hb]
    smul_mem' := by
      intro c v hv
      rcases (by decide : ∀ c : ZMod 2, c=0 ∨ c=1) c with rfl|rfl
      · rw [zero_smul]
        change rmShift (ofZMod 0) W = W
        ext x
        have h : flip (ofZMod 0) x = x := by funext i; simp [flip,ofZMod,zmodToBool]
        rw [rmShift_mem,h]
      · rwa [one_smul] }

lemma rmPeriods_iff (W : Finset (Cube n)) (u : Cube n) :
    (∀ x, x ∈ W ↔ flip u x ∈ W) ↔ toZMod u ∈ rmPeriods W := by
  change _ ↔ rmShift (ofZMod (toZMod u)) W = W
  rw [show ofZMod (toZMod u) = u from (cubeZModEquiv n).left_inv u]
  exact ⟨fun h => Finset.ext fun x => (rmShift_mem u x W).trans (h x).symm,
    fun h x => by rw [← rmShift_mem,h]⟩

noncomputable def rmDirs (U : Submodule (ZMod 2) (RMVec n)) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter (fun u => toZMod u ∈ U)

lemma rmDirs_mem (U : Submodule (ZMod 2) (RMVec n)) (u : Cube n) :
    u ∈ rmDirs U ↔ toZMod u ∈ U := by classical simp [rmDirs]

lemma rmDirs_card (U : Submodule (ZMod 2) (RMVec n)) :
    (rmDirs U).card = 2^Module.finrank (ZMod 2) U := by
  apply affine_plane_card
  exact ⟨ofZMod 0,U,rfl,by intro x; rw [rmDirs_mem,rm_tz,sub_zero]⟩

lemma rm_shift_inside {u : Cube n} (h : W ⊆ P) (hu : ∀ x, x ∈ P ↔ flip u x ∈ P) :
    rmShift u W ⊆ P := fun x hx => (hu x).mpr (h ((rmShift_mem u x W).mp hx))

lemma rm_diff_inside {u : Cube n} (h : W ⊆ P) (hu : ∀ x, x ∈ P ↔ flip u x ∈ P) :
    symmDiff W (rmShift u W) ⊆ P := by
  intro x hx
  exact (Finset.mem_symmDiff.mp hx).elim (fun t => h t.1) (fun t => rm_shift_inside h hu t.1)

lemma rm_tangent {a : Cube n} {U : Submodule (ZMod 2) (RMVec n)}
    (ha : ∀ x, x ∈ P ↔ toZMod x - toZMod a ∈ U)
    {x u : Cube n} (hx : x ∈ P) (hy : flip u x ∈ P) : toZMod u ∈ U := by
  rw [ha,toZMod_flip] at hy
  have e := U.sub_mem hy ((ha x).mp hx)
  rwa [show toZMod x + toZMod u - toZMod a - (toZMod x - toZMod a) = toZMod u by abel] at e

theorem rm_flat_derivative (hkn : k+2 ≤ n) (hm : InRM (n-k) n W)
    (hlt : W.card < 2^(k+1)) (hp : IsAffinePlane n (k+2) P) (hs : W ⊆ P)
    (u : Cube n) (hu : ∀ x, x ∈ P ↔ flip u x ∈ P) (hne : toZMod u ∉ rmPeriods W) :
    (symmDiff W (rmShift u W)).card = 2^(k+1) := by
  let Q := symmDiff W (rmShift u W)
  have hq : Q ⊆ P := rm_diff_inside hs hu
  have hc := affine_plane_card hp
  have hpos : Q.Nonempty := by
    have h := (rm_derivative_bound (by omega : k ≤ n) hm u).resolve_left
      (fun h => hne ((rmPeriods_iff W u).mp h))
    exact Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h)
  have hsmall : Q.card < P.card := by
    have h := symmDiff_card_eq W (rmShift u W)
    rw [rmShift_card] at h
    rw [hc,pow_succ _ (k+1)]
    unfold Q
    omega
  obtain ⟨x,hx⟩ := hpos
  obtain ⟨y,hy,hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  let v := flip x y
  have he : flip v x = y := rm_flip_add x y
  obtain ⟨a,U,_,ha⟩ := hp
  have hv := (affine_plane_period_iff ha v).mpr (rm_tangent ha (hq hx) (by rwa [he]))
  have hmq : InRM (n-(k+1)) n Q := rm_derivative_code (by omega : k < n) hm u
  have hmax := (rm_derivative_bound (by omega : k+1 ≤ n) hmq v).resolve_left
      (fun h => hy' (he ▸ (h x).mp hx))
  have hd : symmDiff Q (rmShift v Q) = P :=
    Finset.eq_of_subset_of_card_le (rm_diff_inside hq hv) (by rw [hc]; exact hmax)
  have hi : Q ∩ rmShift v Q = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    have h := hq (Finset.mem_inter.mp hz).1
    rw [← hd,Finset.mem_symmDiff] at h
    rw [Finset.mem_inter] at hz
    tauto
  have h := symmDiff_card_eq Q (rmShift v Q)
  rw [hi,Finset.card_empty,rmShift_card,hd,hc,pow_succ _ (k+1)] at h
  change Q.card = _
  omega

lemma rm_overlap_sum {a : Cube n} {U : Submodule (ZMod 2) (RMVec n)}
    (ha : ∀ x, x ∈ P ↔ toZMod x - toZMod a ∈ U) (hs : W ⊆ P) :
    ∑ u ∈ rmDirs U, (W ∩ rmShift u W).card = W.card * W.card := by
  classical
  have eq (u : Cube n) : (W ∩ rmShift u W).card =
      ∑ x ∈ W, if flip u x ∈ W then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    congr 1; ext; simp [rmShift_mem]
  simp_rw [eq]
  rw [Finset.sum_comm]
  have hf (x : Cube n) (hx : x ∈ W) :
      (∑ u ∈ rmDirs U, if flip u x ∈ W then (1:ℕ) else 0) = W.card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    refine Finset.card_bij (fun u _ => flip u x) (fun u hu => (Finset.mem_filter.mp hu).2) ?_ ?_
    · intro u _ v _ h
      apply toZMod_inj
      have t := congrArg toZMod h
      rw [toZMod_flip,toZMod_flip] at t
      exact add_left_cancel t
    · intro y hy
      have ht := rm_flip_add x y
      exact ⟨flip x y,Finset.mem_filter.mpr ⟨(rmDirs_mem _ _).mpr
        (rm_tangent ha (hs hx) (by rw [ht]; exact hs hy)), by rwa [ht]⟩,ht⟩
  rw [Finset.sum_congr rfl hf, Finset.sum_const, smul_eq_mul]

theorem rm_flat_period_rank {j : ℕ} (hkn : k+2 ≤ n) (hm : InRM (n-k) n W)
    (hw : W.Nonempty) (hwc : W.card + 2^(j+1) = 2^(k+1))
    (hp : IsAffinePlane n (k+2) P) (hs : W ⊆ P) :
    k + Module.finrank (ZMod 2) (rmPeriods W) = 2*j + 2 := by
  classical
  have hlt : W.card < 2^(k+1) := by
    have : 0 < (2:ℕ)^(j+1) := by positivity
    omega
  obtain ⟨a,U,hd,ha⟩ := hp
  change Module.finrank (ZMod 2) U = k + 2 at hd
  let H := rmPeriods W
  have hsub : rmDirs H ⊆ rmDirs U := by
    intro u hu
    obtain ⟨x,hx⟩ := hw
    have hper := (rmPeriods_iff W u).mpr ((rmDirs_mem _ _).mp hu)
    exact (rmDirs_mem _ _).mpr (rm_tangent ha (hs hx) (hs ((hper x).mp hx)))
  have he (u) (hu : u ∈ rmDirs U) :
      (W ∩ rmShift u W).card + 2^k = W.card + (if u ∈ rmDirs H then 2^k else 0) := by
    by_cases ht : u ∈ rmDirs H
    · have e : rmShift u W = W := by
        ext x
        rw [rmShift_mem]
        exact ((rmPeriods_iff W u).mpr ((rmDirs_mem _ _).mp ht) x).symm
      rw [if_pos ht, e, Finset.inter_self]
    · rw [if_neg ht,add_zero]
      have hd' := rm_flat_derivative hkn hm hlt ⟨a,U,hd,ha⟩ hs u
        ((affine_plane_period_iff ha _).mpr ((rmDirs_mem _ _).mp hu))
        (fun h => ht ((rmDirs_mem _ _).mpr h))
      have h := symmDiff_card_eq W (rmShift u W)
      rw [hd',pow_succ,rmShift_card] at h
      omega
  have hsum := Finset.sum_congr rfl he
  have hfil : (rmDirs U).filter (fun u => u ∈ rmDirs H) = rmDirs H := by
    ext u; rw [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => hsub h)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.sum_filter,hfil,
    rm_overlap_sum ha hs] at hsum
  simp only [Finset.sum_const,smul_eq_mul,rmDirs_card,hd] at hsum
  have hh : (2:ℕ)^k * 2^Module.finrank (ZMod 2) H = 2^(j+1)*2^(j+1) := by
    rw [pow_add] at hsum
    rw [pow_succ _ k] at hwc
    have h : (W.card + 2^(j+1))^2 = ((2:ℕ)^k * 2)^2 := by rw [hwc]
    nlinarith [congrArg (fun x => x * W.card) hwc]
  rw [←pow_add,←pow_add] at hh
  have h := Nat.pow_right_injective (by decide : 2 ≤ 2) hh
  exact h.trans (by omega)
end

-- AXIOMS
#print axioms rm_flip_add
#print axioms rm_tz
#print axioms rmPeriods_iff
#print axioms rmDirs_mem
#print axioms rmDirs_card
#print axioms rm_shift_inside
#print axioms rm_diff_inside
#print axioms rm_tangent
#print axioms rm_flat_derivative
#print axioms rm_overlap_sum
#print axioms rm_flat_period_rank
end GapsVerification
