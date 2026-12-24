module

public import KTMinimum

@[expose] public section

namespace GapsVerification

section
variable {n k : ℕ} {W : Finset (Cube n)}

lemma rmShift_mem (u x : Cube n) (W : Finset (Cube n)) :
    x ∈ rmShift u W ↔ flip u x ∈ W := by simp [rmShift]

lemma rmShift_twice (u v : Cube n) (W : Finset (Cube n)) :
    rmShift u (rmShift v W) = rmShift (flip u v) W := by
  have h (x : Cube n) : flip v (flip u x) = flip (flip u v) x := by
    funext i
    unfold flip
    cases x i <;> cases u i <;> cases v i <;> rfl
  ext x; rw [rmShift_mem,rmShift_mem,rmShift_mem,h]

lemma rmShift_inter (u : Cube n) (A B : Finset (Cube n)) :
    rmShift u (A ∩ B) = rmShift u A ∩ rmShift u B := by
  ext; simp [rmShift]

lemma rmShift_invol (u : Cube n) (W : Finset (Cube n)) :
    rmShift u (rmShift u W) = W := by
  ext; simp [rmShift_mem,flip_flip]

lemma rmShift_small_inter (hk : k ≤ n) (hm : InRM (n-k) n W) (v : Cube n)
    (h : W ≠ rmShift v W) : 2^k + (W ∩ rmShift v W).card ≤ W.card := by
  by_contra! he
  apply h
  ext x
  rw [rmShift_mem]
  exact rm_overlap_period hk hm v he x

lemma rm_derivative_code (hk : k < n) (hm : InRM (n-k) n W) (u : Cube n) :
    InRM (n-(k+1)) n (symmDiff W (rmShift u W)) := by
  let F := fun x => if x ∈ W then (1 : ZMod 2) else 0
  have hf : anfDegLe (n-k) F := (inRM_iff_anfDegLe _ _ _).mp hm
  rw [inRM_iff_anfDegLe]
  have he : (fun x => if x ∈ symmDiff W (rmShift u W) then (1 : ZMod 2) else 0) =
      fun x => F (flip u x) - F x := by
    funext x
    by_cases h : x ∈ W <;> by_cases g : flip u x ∈ W <;>
      simp [Finset.mem_symmDiff,rmShift_mem,h,g,F] <;> decide
  rw [he]
  exact fun I hI => anf_derivative hf u I (by omega)

lemma rm_gap_period_action (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hs : 2*W.card < 3*2^k) (u v : Cube n) (P : Finset (Cube n))
    (he : P = symmDiff W (rmShift u W)) (hc : P.card = 2^(k+1))
    (hv : rmShift v P = P) : W = rmShift v W ∨ rmShift u W = rmShift v W := by
  by_contra! h
  have h₁ := rmShift_small_inter hk hm v h.1
  have h₂ : 2^k + (rmShift u W ∩ rmShift v W).card ≤ W.card := by
    rw [← rmShift_card u (rmShift u W ∩ rmShift v W), rmShift_inter, rmShift_invol, rmShift_twice]
    apply rmShift_small_inter hk hm
    intro t
    apply h.2
    rw [← rmShift_twice] at t
    exact (congrArg (rmShift u) t).trans (rmShift_invol u _)
  have h₃ : (P ∩ rmShift v W).card = 2^k := by
    rw [← hv, ← rmShift_inter, rmShift_card]
    have ht := symmDiff_card_eq W (rmShift u W)
    rw [← he,hc,pow_succ,rmShift_card] at ht
    have hd : P ∩ W = W \ (W ∩ rmShift u W) := by
      ext x
      rw [he]
      simp only [Finset.mem_symmDiff,Finset.mem_inter,Finset.mem_sdiff]
      tauto
    rw [hd,Finset.card_sdiff_of_subset Finset.inter_subset_left]
    omega
  have sub : P ∩ rmShift v W ⊆ (W ∩ rmShift v W) ∪ (rmShift u W ∩ rmShift v W) := by
    intro x hx
    rw [he] at hx
    simp only [Finset.mem_inter,Finset.mem_symmDiff,Finset.mem_union] at hx ⊢
    tauto
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

lemma rm_gap_from_plane (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hs : 2*W.card < 3*2^k) (u : Cube n) (P : Finset (Cube n))
    (he : P = symmDiff W (rmShift u W)) (hp : IsAffinePlane n (k+1) P) :
    W.card = 2^k := by
  have hc := affine_plane_card hp
  obtain ⟨a,U,_,ha⟩ := hp
  have sub : W ⊆ P := by
    intro y hy
    by_contra hn
    have hy' : y ∈ rmShift u W := by
      rw [he,Finset.mem_symmDiff] at hn
      tauto
    let f := fun x => flip (flip a x) y
    have hf : Function.Injective f := by
      intro x z h
      have e := congrArg toZMod h
      unfold f at e
      simp only [toZMod_flip,add_right_inj,add_left_inj] at e
      exact toZMod_inj e
    have hle : P.card ≤ W.card := by
      apply Finset.card_le_card_of_injOn f _ hf.injOn
      intro x hx
      have hu : toZMod (flip a x) ∈ U := by
        rw [toZMod_flip,← zmod2_sub_eq_add]
        exact (ha x).mp hx
      have hv : rmShift (flip a x) P = P := by
        ext z
        rw [rmShift_mem]
        exact ((affine_plane_period_iff ha _).mpr hu z).symm
      change flip (flip a x) y ∈ W
      rw [← rmShift_mem]
      rcases rm_gap_period_action hk hm hs u _ P he hc hv with h|h
      · rwa [← h]
      · rwa [← h]
    rw [hc,pow_succ] at hle
    omega
  have hdis : W ∩ rmShift u W = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have h := sub (Finset.mem_inter.mp hx).1
    rw [he,Finset.mem_symmDiff] at h
    rw [Finset.mem_inter] at hx
    tauto
  have ht := symmDiff_card_eq W (rmShift u W)
  rw [←he,hc,pow_succ,hdis,Finset.card_empty,rmShift_card] at ht
  omega

theorem rm_first_gap {n k : ℕ} {W : Finset (Cube n)} (hk : k ≤ n) (hw : W.Nonempty) (hm : InRM (n-k) n W)
    (hs : 2*W.card < 3*2^k) : W.card = 2^k := by
  by_cases h : W = Finset.univ
  · rw [h,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hs ⊢
    by_cases he : k = n
    · rw [he]
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ n by omega)
    rw [pow_succ] at hle
    omega
  obtain ⟨x,hx⟩ := hw
  obtain ⟨y,hy⟩ : ∃ y, y ∉ W := by
    by_contra! t
    exact h (Finset.eq_univ_of_forall t)
  have hlt : k < n := by
    have lt := Finset.card_lt_card (show W ⊂ Finset.univ from
      Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨y,Finset.mem_univ _,hy⟩)
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at lt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((rm_weight_lower_bound hk ⟨x,hx⟩ hm).trans_lt lt)
  let u := flip x y
  let P := symmDiff W (rmShift u W)
  have hxy : flip u x = y := by
    funext i; unfold u flip; cases x i <;> cases y i <;> rfl
  have hn : P.Nonempty := ⟨x, Finset.mem_symmDiff.mpr (Or.inl ⟨hx,by rwa [rmShift_mem,hxy]⟩)⟩
  have hm' : InRM (n-(k+1)) n P := rm_derivative_code hlt hm u
  have hs' : 2*P.card < 3*2^(k+1) := by
    have t := symmDiff_card_eq W (rmShift u W)
    rw [rmShift_card] at t
    unfold P
    rw [pow_succ]
    omega
  have hc := rm_first_gap (k := k+1) (W := P) hlt hn hm' hs'
  exact rm_gap_from_plane hk hm hs u P rfl (rm_minimum_plane hlt hn hm' hc)
termination_by n-k
decreasing_by omega
end

-- AXIOMS
#print axioms rmShift_mem
#print axioms rmShift_twice
#print axioms rmShift_inter
#print axioms rmShift_invol
#print axioms rmShift_small_inter
#print axioms rm_derivative_code
#print axioms rm_gap_period_action
#print axioms rm_gap_from_plane
#print axioms rm_first_gap
end GapsVerification
