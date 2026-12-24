module

public import RMGeometry

@[expose] public section
namespace GapsVerification
section
variable {n k : ℕ} {W : Finset (Cube n)} {u : Cube n}

lemma rm_pos_iff (W : Finset (Cube n)) (v : Cube n) :
    0 < rmOverlap W v ↔ ∃ x ∈ W, flip v x ∈ W := by
  unfold rmOverlap
  rw [Finset.card_pos]
  simp [Finset.Nonempty,rmShift_mem]

lemma rm_overlap_gap (hk : k < n) (hm : InRM (n-k) n W) (v : Cube n) :
    W.card ≤ 2^k + rmOverlap W v ∨
      2 * rmOverlap W v + 3 * 2^k ≤ 2*W.card := by
  by_contra! h
  have ht := symmDiff_card_eq W (rmShift v W)
  rw [rmShift_card] at ht
  unfold rmOverlap at h
  have he := rm_first_gap (by omega : k+1 ≤ n)
    (Finset.card_pos.mp (by omega : 0 < (symmDiff W (rmShift v W)).card))
    (rm_derivative_code hk hm v) (by rw [pow_succ]; omega)
  rw [pow_succ] at he
  omega

lemma rm_both_bound (hk : k < n) (hm : InRM (n-k) n W)
    (hlt : W.card < 2^(k+1)) (h : rmOverlap W u = 0) (v : Cube n)
    (ha : 0 < rmOverlap W v) (hb : 0 < rmOverlap W (flip u v)) :
    rmOverlap W v + rmOverlap W (flip u v) + 2^k ≤ W.card := by
  have hn : toZMod v ∉ rmPeriods (symmDiff W (rmShift u W)) := by
    rw [rm_shift_period_iff hk.le hm hlt h]
    have hz := (rm_pos_iff W u).not.mp (by omega)
    rintro (a|a)
    · obtain ⟨x,hx,hx'⟩ := (rm_pos_iff _ _).mp hb
      rw [←rm_add_flip] at hx'
      exact hz ⟨x,hx,((rmPeriods_iff _ _).mpr a _).mpr hx'⟩
    · obtain ⟨x,hx,hx'⟩ := (rm_pos_iff _ _).mp ha
      have e := ((rmPeriods_iff _ _).mpr a _).mp hx'
      rw [rm_comm u v,←rm_add_flip,flip_flip] at e
      exact hz ⟨x,hx,e⟩
  have t := rm_bound (k := k+1) hk (rm_derivative_code hk hm u) hn
  rw [rm_shift_sum h,rm_shift_card h,pow_succ] at t
  omega

lemma rm_lift_plane (hk : k < n) (hm : InRM (n-k) n W)
    (hlo : 2^k < W.card) (hlt : W.card < 2^(k+1)) (h : rmOverlap W u = 0)
    {P : Finset (Cube n)} (hp : IsAffinePlane n (k+3) P)
    (hs : symmDiff W (rmShift u W) ⊆ P) :
    ∃ B, IsAffinePlane n (k+2) B ∧ W ⊆ B := by
  classical
  have hkn : k+3 ≤ n := by
    have hc := Finset.card_le_univ P
    rw [affine_plane_card hp,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  obtain ⟨a,U,hd,ha⟩ := hp
  change Module.finrank (ZMod 2) U = k + 3 at hd
  have hno := (rm_pos_iff W u).not.mp (by omega)
  have hw : W ⊆ P := fun x hx => hs (Finset.mem_symmDiff.mpr
    (Or.inl ⟨hx,fun e => hno ⟨x,hx,(rmShift_mem _ _ _).mp e⟩⟩))
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlo)
  have hu : toZMod u ∈ U := by
    apply rm_tangent ha (hw hb)
    apply hs
    rw [Finset.mem_symmDiff]
    exact Or.inr ⟨(rmShift_mem _ _ _).mpr (by rwa [flip_flip]),fun e => hno ⟨b,hb,e⟩⟩
  have inside (v) (hv : 0 < rmOverlap W v) : toZMod v ∈ U := by
    obtain ⟨x,hx,hy⟩ := (rm_pos_iff _ _).mp hv
    exact rm_tangent ha (hw hx) (hw hy)
  have pair (v) (hv : toZMod v ∈ U) :
      (W.card ≤ 2^k + rmOverlap W v ∧ rmOverlap W (flip u v) = 0) ∨
      (W.card ≤ 2^k + rmOverlap W (flip u v) ∧ rmOverlap W v = 0) := by
    have t : W.card ≤ 2^k + rmOverlap W v + rmOverlap W (flip u v) := by
      by_cases he : toZMod v ∈ rmPeriods (symmDiff W (rmShift u W))
      · have e := rm_overlap_per he
        rw [rm_shift_sum h,rm_shift_card h] at e
        omega
      have ht : (symmDiff W (rmShift u W)).card < 2^(k+1+1) := by
        rw [rm_shift_card h,pow_succ _ (k+1)]; omega
      have e := rm_flat_derivative (k := k+1) hkn (rm_derivative_code hk hm u) ht
        ⟨a,U,hd,ha⟩ hs v ((affine_plane_period_iff ha v).mpr hv) he
      have eq := symmDiff_card_eq (symmDiff W (rmShift u W)) (rmShift v (symmDiff W (rmShift u W)))
      rw [e,rmShift_card] at eq
      change 2^(k+1+1) + 2*rmOverlap (symmDiff W (rmShift u W)) v = _ at eq
      rw [rm_shift_sum h,rm_shift_card h,pow_succ,pow_succ] at eq
      omega
    have g := rm_overlap_gap hk hm v
    have g' := rm_overlap_gap hk hm (flip u v)
    by_cases e : 0 < rmOverlap W v ∧ 0 < rmOverlap W (flip u v)
    · have e' := rm_both_bound hk hm hlt h v e.1 e.2
      rw [pow_succ] at hlt
      omega
    omega
  have big (v) (hv : 0 < rmOverlap W v) : W.card ≤ 2^k + rmOverlap W v := by
    have t := pair v (inside v hv)
    omega
  have add (v z) (hv : 0 < rmOverlap W v) (hz : 0 < rmOverlap W z) :
      0 < rmOverlap W (flip z v) := by
    by_contra! he
    have h' := Nat.eq_zero_of_le_zero he
    have hv' := big v hv
    have hz' := big z hz
    have eq : flip (flip z v) v = z := by rw [rm_comm z v,rm_flip_add]
    have t := rm_both_bound hk hm hlt h' v hv (by rwa [eq])
    rw [eq] at t
    omega
  have hzero : 0 < rmOverlap W (ofZMod 0) := by
    apply (rm_pos_iff _ _).mpr
    exact ⟨b,hb,by rwa [show flip (ofZMod 0) b = b by apply toZMod_inj; rw [toZMod_flip,rm_tz,add_zero]]⟩
  let V : Submodule (ZMod 2) (RMVec n) :=
    { carrier := {z | 0 < rmOverlap W (ofZMod z)}
      zero_mem' := hzero
      add_mem' := by
        intro x y hx hy
        have e : ofZMod (x+y) = flip (ofZMod y) (ofZMod x) := by
          apply toZMod_inj; rw [toZMod_flip,rm_tz,rm_tz,rm_tz]
        change 0 < rmOverlap W (ofZMod (x+y))
        rw [e]; exact add _ _ hx hy
      smul_mem' := by
        intro c z hz
        rcases (by decide : ∀ t : ZMod 2, t=0 ∨ t=1) c with rfl|rfl
        · rw [zero_smul]; exact hzero
        · rwa [one_smul] }
  have mem (v : Cube n) : toZMod v ∈ V ↔ 0 < rmOverlap W v := by
    change 0 < rmOverlap W (ofZMod (toZMod v)) ↔ _
    rw [show ofZMod (toZMod v) = v from (cubeZModEquiv n).left_inv v]
  have uni : rmDirs U = rmDirs V ∪ rmShift u (rmDirs V) := by
    ext v
    rw [Finset.mem_union,rmShift_mem,rmDirs_mem,rmDirs_mem,rmDirs_mem,mem,mem]
    constructor
    · intro hv; have := pair v hv; omega
    · rintro (hv|hv)
      · exact inside _ hv
      · have t := U.sub_mem (inside _ hv) hu
        rwa [toZMod_flip,add_sub_cancel_right] at t
  have dis : Disjoint (rmDirs V) (rmShift u (rmDirs V)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [rmDirs_mem,mem] at hv
    rw [rmShift_mem,rmDirs_mem,mem] at hv'
    have := pair v (inside _ hv)
    omega
  have hdim : Module.finrank (ZMod 2) V = k+2 := by
    have e := congrArg Finset.card uni
    rw [Finset.card_union_of_disjoint dis,rmShift_card,rmDirs_card,rmDirs_card,hd,
      pow_succ _ (k+2)] at e
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2^Module.finrank (ZMod 2) V = 2^(k+2) by omega)
  refine ⟨Finset.univ.filter (fun x => toZMod x - toZMod b ∈ V),
    ⟨b,V,hdim,by simp⟩,?_⟩
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [zmod2_sub_eq_add,←toZMod_flip,mem,rm_pos_iff]
  exact ⟨b,hb,by rwa [rm_flip_add]⟩
end

def RMFullDifferences : Prop :=
  ∀ (n k j : ℕ) (W : Finset (Cube n)),
    2 ≤ j → j+2 ≤ k → k ≤ n → InRM (n-k) n W →
    W.card + 2^(j+1) = 2^(k+1) →
    Module.finrank (ZMod 2) (rmPeriods W) + 1 < j →
    (∀ v, 0 < rmOverlap W v) → n ≤ k+2

lemma rm_strict_dim {n k : ℕ} {W : Finset (Cube n)}
    (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hlo : 2^k < W.card) (hlt : W.card < 2^(k+1)) : k+2 ≤ n := by
  have hc := Finset.card_le_univ W
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  have hkn := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hc)
  by_contra! ht
  have eq : n = k+1 := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlo)
  have lt : W.card < (Finset.univ : Finset (Cube n)).card := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,show (2:ℕ)^n=2^(k+1) by rw [eq]]; exact hlt
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  let u := flip x y
  have h := (rm_derivative_bound hk hm u).resolve_left
    (fun e => hy (by simpa [u,rm_flip_add] using (e x).mp hx))
  have hu := Finset.eq_univ_of_card (s := symmDiff W (rmShift u W)) (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have t := Finset.card_le_univ (symmDiff W (rmShift u W))
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at t
    rw [←eq] at h
    omega)
  have he : W ∩ rmShift u W = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    have hh : z ∈ symmDiff W (rmShift u W) := hu.symm ▸ Finset.mem_univ _
    rw [Finset.mem_symmDiff] at hh
    rw [Finset.mem_inter] at hz
    tauto
  have e := symmDiff_card_eq W (rmShift u W)
  rw [he,Finset.card_empty,hu,rmShift_card,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,show (2:ℕ)^n=2^(k+1) by rw [eq],pow_succ] at e
  omega

theorem rm_thin_induction (H : RMFullDifferences) (n k j : ℕ) (W : Finset (Cube n))
    (hj : 2 ≤ j) (hjk : j+2 ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1))
    (hd : Module.finrank (ZMod 2) (rmPeriods W) + 1 < j) :
    ∃ P, IsAffinePlane n (k+2) P ∧ W ⊆ P := by
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 0 < (2:ℕ)^(j+1) := by positivity
  have hlo : 2^k < W.card := by rw [pow_succ _ k] at hw; omega
  have hlt : W.card < 2^(k+1) := by omega
  have hkn := rm_strict_dim hk hm hlo hlt
  by_cases h : ∀ v, 0 < rmOverlap W v
  · have eq := le_antisymm (H n k j W hj hjk hk hm hw hd h) hkn
    refine ⟨Finset.univ,⟨fun _ => false,⊤,?_,by simp⟩,Finset.subset_univ _⟩
    rw [submoduleFinrank,finrank_top,Module.finrank_fin_fun,eq]
  push Not at h
  obtain ⟨u,hu⟩ := h
  have hz := Nat.eq_zero_of_le_zero hu
  have hr := rm_shift_rank hk hm hlt hz
  have e : (symmDiff W (rmShift u W)).card + 2^(j+1+1) = 2^(k+1+1) := by
    rw [rm_shift_card hz,pow_succ _ (j+1),pow_succ _ (k+1)]; omega
  obtain ⟨P,hp,hs⟩ := rm_thin_induction H n (k+1) (j+1) _
    (by omega) (by omega) (by omega) (rm_derivative_code (by omega : k < n) hm u) e (by omega)
  exact rm_lift_plane (by omega : k < n) hm hlo hlt hz hp hs
termination_by n-k
decreasing_by omega

theorem gaps_from_full_differences (H : RMFullDifferences) : GapsStatement :=
  gaps_from_thin_geometry (rm_thin_induction H)

-- AXIOMS
#print axioms rm_pos_iff
#print axioms rm_overlap_gap
#print axioms rm_both_bound
#print axioms rm_lift_plane
#print axioms rm_strict_dim
#print axioms rm_thin_induction
#print axioms gaps_from_full_differences
end GapsVerification
