module

public import RMIncidence

@[expose] public section
namespace GapsVerification
section
variable {n k j p : ℕ} {W : Finset (Cube n)} {a : RMVec n}
    {L : RMVec n →ₗ[ZMod 2] RMVec (p+1)} {u : RMVec (p+1)}

lemma kt_period_slices (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    (hn : ∀ t, t ≠ 0 → (rmSlice W a L t).Nonempty) (t : RMVec (p+1)) :
    rmPeriods W ≤ rmPeriods (rmSlice W a L t) := by
  intro v hv
  let z := ofZMod v
  have ht : toZMod z = v := rm_tz v
  have hper := (rmPeriods_iff W z).mpr (by rwa [ht])
  have e (x) : L (toZMod (flip z x) - a) = L (toZMod x - a) + L v := by
    rw [toZMod_flip,ht,show toZMod x + v - a = toZMod x - a + v by abel,map_add]
  have h0 : L v = 0 := by
    by_contra h
    obtain ⟨x,hx⟩ := hn _ h
    obtain ⟨hw,hl⟩ := Finset.mem_filter.mp hx
    apply he _ ((hper x).mp hw)
    rw [e,hl,zmod2_add_self]
  rw [← ht,← rmPeriods_iff]
  intro x
  simp only [rmSlice,Finset.mem_filter,e,h0,add_zero,hper x]

lemma kt_rank_upper (hjk : j+2 ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) : rmRank (rmPeriods W) ≤ j := by
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have hlo : 2^k < W.card := by rw [pow_succ _ k] at hw; omega
  have hkn := rm_strict_dim hk hm hlo (by omega)
  obtain ⟨p,a,L,u,hp,hpk,hu,he,_,hj',hsize,ha,_⟩ := rm_layers hk hm hlo hw
  have hn (t) (ht : t ≠ 0) : (rmSlice W a L t).Nonempty := by
    rw [← Finset.card_pos]
    by_cases h : t = u
    · have hd : (2:ℕ)^(j+1) ≤ 2^(k-p) := Nat.pow_le_pow_right (by decide) hj'
      rw [h]; omega
    · rw [affine_plane_card (ha t ht h)]; positivity
  obtain ⟨b,hb,hbu⟩ := rm_other_label hp hu
  let c := b+u
  have hc : c ≠ 0 := rm_add_ne_zero hbu
  have hbc : b ≠ c := fun e => hu (add_left_cancel (e.symm.trans (add_zero b).symm))
  have hcu : c ≠ u := fun e => hb (add_right_cancel (e.trans (zero_add u).symm))
  have hsum : b+c = u := by unfold c; rw [← add_assoc,zmod2_add_self,zero_add]
  have hi := rm_pair_rank hp hpk hkn hm he hb hc hbc (ha b hb hbu) (ha c hc hcu) hj'
    (by rw [hsum]; exact hsize)
  exact (Submodule.finrank_mono (le_inf (kt_period_slices he hn b) (kt_period_slices he hn c))).trans hi.le

lemma kt_full_low_rank (hjk : j+2 ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) (hd : rmRank (rmPeriods W) < j)
    (hpos : ∀ v, 0 < rmOverlap W v) : n ≤ k+2 := by
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have hlo : 2^k < W.card := by rw [pow_succ _ k] at hw; omega
  have hkn := rm_strict_dim hk hm hlo (by omega)
  obtain ⟨p,a,L,u,hp,hpk,hu,he,hs,hj',hsize,ha,hu'⟩ := rm_layers hk hm hlo hw
  let B := rmSlice W a L
  let D := fun t => rmPeriods (B t)
  have hsmall : (B u).card < 2^k := by
    have hle : 2^(k-p+1) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hle
    change (B u).card + _ = _ at hsize
    omega
  have no_common (H : Submodule (ZMod 2) (RMVec n)) (hr : rmRank H = j)
      (ht : ∀ t, t ≠ 0 → t ≠ u → H ≤ D t) : False := by
    have hle : rmRank H ≤ rmRank (rmPeriods W) :=
      Submodule.finrank_mono (rm_global_period hk hm he hsmall ht)
    change rmRank (rmPeriods W) < j at hd
    omega
  obtain ⟨b,hb,hbu⟩ := rm_other_label hp hu
  let c := b+u
  have hc : c ≠ 0 := rm_add_ne_zero hbu
  have hbc : b ≠ c := fun e => hu (add_left_cancel (e.symm.trans (add_zero b).symm))
  have hcu : c ≠ u := fun e => hb (add_right_cancel (e.trans (zero_add u).symm))
  have hsum : b+c = u := by unfold c; rw [← add_assoc,zmod2_add_self,zero_add]
  have hH : rmRank (D b ⊓ D c) = j := by
    apply rm_pair_rank hp hpk hkn hm he hb hc hbc (ha b hb hbu) (ha c hc hcu) hj'
    rw [hsum]; exact hsize
  have pair (v t) (hv : v ≠ 0) (ht : t ≠ 0) (hvt : v ≠ t)
      (hv' : IsAffinePlane n (k-p) (B v)) (ht' : IsAffinePlane n (k-p) (B t))
      (hx : IsAffinePlane n (k-p) (B (v+t))) : rmRank (D v ⊓ D t) + 1 = k-p := by
    have e : k-p-1+1 = k-p := by omega
    have eq : rmRank (D v ⊓ D t) = k-p-1 := by
      apply rm_pair_rank hp hpk hkn hm he hv ht hvt hv' ht' e.le
      rw [e,affine_plane_card hx,two_mul]
    omega
  rcases hj'.eq_or_lt with heq|hlt
  · have all_planes (t) (ht : t ≠ 0) : IsAffinePlane n (k-p) (B t) := by
      by_cases h : t = u
      · subst t; exact hu' heq
      · exact ha t ht h
    have dims (t) (ht : t ≠ 0) : rmRank (D t) = k-p := (rm_plane_dir (all_planes t ht)).1
    have ints (t v) (ht : t ≠ 0) (hv : v ≠ 0) (hne : t ≠ v) :
        rmRank (D t ⊓ D v) + 1 = k-p :=
      pair t v ht hv hne (all_planes t ht) (all_planes v hv) (all_planes _ (rm_add_ne_zero hne))
    have hall := rm_clique D dims ints hb hc hbc
      (fun h => no_common _ hH (fun t ht _ => h t ht))
    have hsup : rmRank (D b ⊔ D c) = k-p+1 := by
      have hr := Submodule.finrank_sup_add_finrank_inf_eq (D b) (D c)
      change rmRank (D b ⊔ D c) + rmRank (D b ⊓ D c) = rmRank (D b) + rmRank (D c) at hr
      rw [hH,dims b hb,dims c hc] at hr
      omega
    exact rm_kernel_bound hpk he hs hpos all_planes hsup hall
  · exfalso
    apply no_common _ hH
    intro t ht htu
    by_cases hbt : b = t
    · rw [← hbt]; exact inf_le_left
    by_cases hct : c = t
    · rw [← hct]; exact inf_le_right
    have hbt' : b+t ≠ u := fun e => hct (add_left_cancel (hsum.trans e.symm))
    have hct' : c+t ≠ u := fun e => hbt (add_left_cancel (((add_comm c b).trans hsum).trans e.symm))
    have h₁ := pair b t hb ht hbt (ha b hb hbu) (ha t ht htu)
      (ha _ (rm_add_ne_zero hbt) hbt')
    have h₂ := pair c t hc ht hct (ha c hc hcu) (ha t ht htu)
      (ha _ (rm_add_ne_zero hct) hct')
    exact rm_common_dir (D := D t) (rm_plane_dir (ha t ht htu)).1 h₁ h₂ (by omega)

theorem kt_low_rank_plane {n k j : ℕ} {W : Finset (Cube n)} (hjk : j+2 ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) (hd : rmRank (rmPeriods W) < j) :
    ∃ P, IsAffinePlane n (k+2) P ∧ W ⊆ P := by
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have hlo : 2^k < W.card := by rw [pow_succ _ k] at hw; omega
  have hlt : W.card < 2^(k+1) := by omega
  have hkn := rm_strict_dim hk hm hlo hlt
  by_cases h : ∀ v, 0 < rmOverlap W v
  · have eq := le_antisymm (kt_full_low_rank hjk hk hm hw hd h) hkn
    refine ⟨Finset.univ,⟨fun _ => false,⊤,?_,by simp⟩,Finset.subset_univ _⟩
    rw [submoduleFinrank,finrank_top,Module.finrank_fin_fun,eq]
  push Not at h
  obtain ⟨u,hu⟩ := h
  have hz := Nat.eq_zero_of_le_zero hu
  have hr := rm_shift_rank hk hm hlt hz
  have e : (symmDiff W (rmShift u W)).card + 2^(j+1+1) = 2^(k+1+1) := by
    rw [rm_shift_card hz,pow_succ _ (j+1),pow_succ _ (k+1)]; omega
  have rd : rmRank (rmPeriods (symmDiff W (rmShift u W))) < j+1 :=
    lt_of_le_of_lt hr (Nat.succ_lt_succ hd)
  obtain ⟨P,hp,hs⟩ := kt_low_rank_plane (by omega : j+1+2 ≤ k+1) (by omega : k+1 ≤ n)
    (rm_derivative_code (by omega : k < n) hm u) e rd
  exact rm_lift_plane (by omega : k < n) hm hlo hlt hz hp hs
termination_by n-k
decreasing_by omega

theorem kt_rank_dichotomy (hjk : j+2 ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) :
    rmRank (rmPeriods W) = j ∨
    (3 ≤ k-j ∧ 2*(k-j) ≤ k+2 ∧ k + rmRank (rmPeriods W) = 2*j+2 ∧
      ∃ P, IsAffinePlane n (k+2) P ∧ W ⊆ P) := by
  rcases (kt_rank_upper hjk hk hm hw).eq_or_lt with e|h
  · exact Or.inl e
  obtain ⟨P,hp,hs⟩ := kt_low_rank_plane hjk hk hm hw h
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have hlo : 2^k < W.card := by rw [pow_succ _ k] at hw; omega
  have hkn := rm_strict_dim hk hm hlo (by omega)
  have hr : k + rmRank (rmPeriods W) = 2*j+2 :=
    rm_flat_period_rank hkn hm (Finset.card_pos.mp (Nat.zero_lt_of_lt hlo)) hw hp hs
  exact Or.inr ⟨by omega,by omega,hr,P,hp,hs⟩
end

-- AXIOMS
#print axioms kt_period_slices
#print axioms kt_rank_upper
#print axioms kt_full_low_rank
#print axioms kt_low_rank_plane
#print axioms kt_rank_dichotomy
end GapsVerification
