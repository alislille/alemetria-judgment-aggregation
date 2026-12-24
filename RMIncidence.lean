module

public import RMTriple

@[expose] public section
namespace GapsVerification
section
variable {n l k p : ℕ} {W : Finset (Cube n)}
    {a : RMVec n} {L : RMVec n →ₗ[ZMod 2] RMVec (p+1)}
    {u : RMVec (p+1)}

noncomputable abbrev rmRank (A : Submodule (ZMod 2) (RMVec n)) := Module.finrank (ZMod 2) A

lemma rm_common_dir {A B D : Submodule (ZMod 2) (RMVec n)}
    (hd : rmRank D = l) (ha : rmRank (A ⊓ D) + 1 = l) (hb : rmRank (B ⊓ D) + 1 = l)
    (hs : rmRank (A ⊓ B) + 2 ≤ l) : A ⊓ B ≤ D := by
  by_contra h
  have ht := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr h)
  rw [inf_inf_distrib_right] at ht
  have hm := Submodule.finrank_mono (show (A ⊓ D) ⊔ (B ⊓ D) ≤ D from sup_le inf_le_right inf_le_right)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ D) (B ⊓ D)
  unfold rmRank at *
  omega

lemma rm_span_dir {F G D K : Submodule (ZMod 2) (RMVec n)}
    (hd : rmRank D = l) (hf : rmRank F + 1 = l) (hg : rmRank G + 1 = l)
    (hfd : F ≤ D) (hgd : G ≤ D) (hfk : F ≤ K) (hgk : G ≤ K)
    (h : ¬ F ≤ G) : D ≤ K := by
  have ht := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr h)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq F G
  have hle := sup_le hfd hgd
  have hm := Submodule.finrank_mono hle
  have eq := Submodule.eq_of_le_of_finrank_eq hle (by unfold rmRank at hd hf hg; omega)
  exact eq ▸ (show F ⊔ G ≤ K from sup_le hfk hgk)

lemma rm_clique {q : ℕ} (D : RMVec q → Submodule (ZMod 2) (RMVec n))
    (hd : ∀ t, t ≠ 0 → rmRank (D t) = l)
    (hi : ∀ t v, t ≠ 0 → v ≠ 0 → t ≠ v → rmRank (D t ⊓ D v) + 1 = l)
    {b c : RMVec q} (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h : ¬ ∀ t, t ≠ 0 → D b ⊓ D c ≤ D t) :
    ∀ t, t ≠ 0 → D t ≤ D b ⊔ D c := by
  have aux (t) (ht : t ≠ 0) (hn : ¬ D b ⊓ D c ≤ D t) : D t ≤ D b ⊔ D c := by
    have hb' : b ≠ t := by rintro rfl; exact hn inf_le_left
    have hc' : c ≠ t := by rintro rfl; exact hn inf_le_right
    by_contra hne
    have hlt : rmRank (D b ⊓ D c ⊓ D t) < rmRank (D b ⊓ D c) :=
      Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr hn)
    apply hne
    refine rm_span_dir (hd t ht) (hi b t hb ht hb') (hi c t hc ht hc')
      inf_le_right inf_le_right (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right) ?_
    intro e
    rw [inf_inf_distrib_right,inf_eq_left.mpr e] at hlt
    have := hi b c hb hc hbc
    have := hi b t hb ht hb'
    omega
  push Not at h
  obtain ⟨v,hv,hv'⟩ := h
  intro t ht
  by_cases hh : D b ⊓ D c ≤ D t
  · have htv : t ≠ v := by rintro rfl; exact hv' hh
    exact rm_span_dir (hd t ht) (hi b c hb hc hbc) (hi t v ht hv htv) hh inf_le_left
      (inf_le_left.trans le_sup_left) (inf_le_right.trans (aux v hv hv')) (fun e => hv' (e.trans inf_le_right))
  · exact aux t ht hh

lemma rm_global_period (hk : k ≤ n) (hm : InRM (n-k) n W)
    (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    (hu : (rmSlice W a L u).card < 2^k) {H : Submodule (ZMod 2) (RMVec n)}
    (hs : ∀ b, b ≠ 0 → b ≠ u → H ≤ rmPeriods (rmSlice W a L b)) : H ≤ rmPeriods W := by
  intro v hv
  let t := ofZMod v
  have ht : toZMod t = v := rm_tz v
  have aux (x) (hx : x ∈ W) (hf : flip t x ∉ W) : x ∈ rmSlice W a L u := by
    refine Finset.mem_filter.mpr ⟨hx,?_⟩
    by_contra h
    have hper := hs _ (he x hx) h hv
    rw [← ht] at hper
    have hz := ((rmPeriods_iff _ t).mpr hper x).mp (Finset.mem_filter.mpr ⟨hx,rfl⟩)
    exact hf (Finset.mem_filter.mp hz).1
  let E := rmSlice W a L u
  have sub : symmDiff W (rmShift t W) ⊆ E ∪ rmShift t E := by
    intro x hx
    simp only [Finset.mem_symmDiff,rmShift_mem] at hx
    rw [Finset.mem_union,rmShift_mem]
    rcases hx with ⟨h,h'⟩|⟨h,h'⟩
    · exact Or.inl (aux x h h')
    · exact Or.inr (aux _ h (by rwa [flip_flip]))
  rcases rm_derivative_bound hk hm t with h|h
  · exact ht ▸ (rmPeriods_iff W t).mp h
  · have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [rmShift_card] at le
    change E.card < _ at hu
    rw [pow_succ] at h
    omega

lemma rm_kernel_bound (hk : p ≤ k) (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    (hs : Function.Surjective L) (hpos : ∀ v, 0 < rmOverlap W v)
    (ha : ∀ b, b ≠ 0 → IsAffinePlane n (k-p) (rmSlice W a L b))
    {K : Submodule (ZMod 2) (RMVec n)} (hK : rmRank K = k-p+1)
    (h : ∀ b, b ≠ 0 → rmPeriods (rmSlice W a L b) ≤ K) : n ≤ k+2 := by
  have hker : LinearMap.ker L ≤ K := by
    intro v hv
    let t := ofZMod v
    have ht : toZMod t = v := rm_tz v
    obtain ⟨x,hx,hy⟩ := (rm_pos_iff W t).mp (hpos t)
    let b := L (toZMod x - a)
    have hb : b ≠ 0 := he x hx
    have hx' : x ∈ rmSlice W a L b := Finset.mem_filter.mpr ⟨hx,rfl⟩
    have hy' : flip t x ∈ rmSlice W a L b := by
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      change L v = 0 at hv
      rw [toZMod_flip,ht,show toZMod x + v - a = toZMod x - a + v by abel,map_add,hv,add_zero]
    have ht' := ((rm_plane_dir (ha b hb)).2 x hx' _).mp hy'
    rw [toZMod_flip,add_sub_cancel_left,ht] at ht'
    exact h b hb ht'
  have e := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at e
  have := Submodule.finrank_mono hker
  unfold rmRank at hK
  omega

lemma rm_other_label (hp : 0 < p) (hu : u ≠ 0) : ∃ b, b ≠ 0 ∧ b ≠ u := by
  have lt : ({u,0} : Finset (RMVec (p+1))).card < (Finset.univ : Finset (RMVec (p+1))).card := by
    rw [Finset.card_pair hu,Finset.card_univ]
    have e : 2^1 < (2:ℕ)^(p+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    simpa [RMVec] using e
  obtain ⟨b,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  exact ⟨b,h.2,h.1⟩
end

-- AXIOMS
#print axioms rm_common_dir
#print axioms rm_span_dir
#print axioms rm_clique
#print axioms rm_global_period
#print axioms rm_kernel_bound
#print axioms rm_other_label
end GapsVerification
