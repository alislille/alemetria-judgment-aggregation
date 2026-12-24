module

public import RMRestrict

@[expose] public section

namespace GapsVerification

section
variable {n k : ℕ} {W : Finset (Cube n)}

lemma rm_missing_triple (hw : W.Nonempty) (lo : 2^k < W.card) (up : W.card < 2^(k+1)) :
    ∃ a : RMVec n, (∀ x ∈ W, toZMod x ≠ a) ∧
      ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, a = toZMod x - toZMod y + toZMod z := by
  classical
  by_contra h
  obtain ⟨y,hy⟩ := hw
  let U : Submodule (ZMod 2) (RMVec n) :=
    { carrier := {v | ∃ x ∈ W, toZMod x - toZMod y = v}
      zero_mem' := ⟨y,hy,sub_self _⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩
        have hex : ∃ w ∈ W, toZMod w = toZMod x - toZMod y + toZMod z := by
          by_contra! hn
          exact h ⟨_,hn,x,hx,y,hy,z,hz,rfl⟩
        obtain ⟨w,hw,he⟩ := hex
        exact ⟨w,hw,by rw [he]; abel⟩
      smul_mem' := by
        intro c v hv
        rcases (by decide : ∀ t : ZMod 2, t=0 ∨ t=1) c with rfl|rfl
        · rw [zero_smul]; exact ⟨y,hy,sub_self _⟩
        · rwa [one_smul] }
  have hp : IsAffinePlane n (Module.finrank (ZMod 2) U) W := by
    refine ⟨y,U,rfl,fun x => ⟨fun hx => ⟨x,hx,rfl⟩,?_⟩⟩
    rintro ⟨z,hz,e⟩
    exact toZMod_inj (sub_left_inj.mp e) ▸ hz
  rw [affine_plane_card hp] at lo up
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lo
  have lt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp up
  omega

theorem rm_empty_projection (hw : W.Nonempty) (lo : 2^k < W.card) (up : W.card < 2^(k+1)) :
    ∃ (p : ℕ) (a : RMVec n) (L : RMVec n →ₗ[ZMod 2] RMVec (p+1)),
      0 < p ∧ (∀ x ∈ W, L (toZMod x - a) ≠ 0) ∧
      (∀ v, v ≠ 0 → ∃ x ∈ W, L (toZMod x - a) = v) := by
  classical
  obtain ⟨a,ha,x,hx,y,hy,z,hz,e⟩ := rm_missing_triple hw lo up
  let P := fun q => ∃ L : RMVec n →ₗ[ZMod 2] RMVec q, ∀ x ∈ W, L (toZMod x - a) ≠ 0
  have hex : ∃ q, P q := ⟨n,LinearMap.id,fun w h => sub_ne_zero.mpr (ha w h)⟩
  let q := Nat.find hex
  have hq : P q := Nat.find_spec hex
  have hmin : ∀ i < q, ¬ P i := fun _ hi => Nat.find_min hex hi
  cases he : q with
  | zero =>
    rw [he] at hq
    obtain ⟨L,hL⟩ := hq
    exact False.elim (hL x hx (Subsingleton.elim _ _))
  | succ p =>
    rw [he] at hq hmin
    obtain ⟨L,hL⟩ := hq
    refine ⟨p,a,L,?_,hL,?_⟩
    · by_contra! hp
      have hz' : p = 0 := by omega
      subst p
      have eq (w : Cube n) (h : w ∈ W) : L (toZMod w - a) = 1 := by
        exact ((by decide : ∀ v : Fin 1 → ZMod 2, v=0 ∨ v=1) _).resolve_left (hL _ h)
      have hsum : L (toZMod x-a) - L (toZMod y-a) + L (toZMod z-a) = 0 := by
        rw [←map_sub,←map_add,show toZMod x-a-(toZMod y-a)+(toZMod z-a) = 0 by rw [e]; abel,map_zero]
      rw [eq _ hx,eq _ hy,eq _ hz,sub_self,zero_add] at hsum
      exact one_ne_zero (congrFun hsum 0)
    · intro v hv
      by_contra! hn
      obtain ⟨i,hi⟩ : ∃ i, v i = 1 := by
        by_contra! h
        exact hv (funext fun i => ((by decide : ∀ c : ZMod 2, c=0 ∨ c=1) (v i)).resolve_right (h i))
      apply hmin p (by omega)
      refine ⟨(rmDrop v i).comp L, fun w h => ?_⟩
      rw [LinearMap.comp_apply,ne_eq,rmDrop_ker hi]
      exact not_or.mpr ⟨hL w h, hn w h⟩
end

lemma rm_layer_sum {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (L T : ℕ) (hn : S.Nonempty) (hc : S.card+1 = T)
    (hl : ∀ v ∈ S, L ≤ f v) (hg : ∀ v ∈ S, 2*f v < 3*L → f v = L)
    (hs : (∑ v ∈ S, f v) < T*L) :
    ∃ u ∈ S, f u < 2*L ∧ (∑ v ∈ S, f v) + 2*L = T*L + f u := by
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image S f hn
  have h₁ := Finset.sum_erase_add S f hu
  have hp : 0 < S.card := Finset.card_pos.mpr hn
  have hbase : (S.erase u).card * L + 2*L = T*L := by
    rw [← add_mul, Finset.card_erase_of_mem hu, show S.card - 1 + 2 = T by omega]
  have hconst : ∀ v ∈ S.erase u, f v = L := by
    intro v hv
    have hv' := (Finset.mem_erase.mp hv).2
    apply hg v hv'
    have h₂ := Finset.sum_erase_add (S.erase u) f hv
    have hh := hmax v hv'
    have hn' := Finset.card_pos.mpr (show (S.erase u).Nonempty from ⟨v,hv⟩)
    have hlow : ((S.erase u).erase v).card * L ≤ ∑ t ∈ (S.erase u).erase v, f t := by
      simpa using (Finset.sum_le_sum (s := (S.erase u).erase v) (f := fun _ => L)
        (g := f) (fun t ht => hl t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2))
    have hh' : ((S.erase u).erase v).card * L + L = (S.erase u).card * L := by
      rw [← Nat.succ_mul, Finset.card_erase_of_mem hv, show ((S.erase u).card - 1).succ = (S.erase u).card by omega]
    omega
  have he : (∑ v ∈ S.erase u, f v) = (S.erase u).card * L := by
    rw [Finset.sum_congr rfl hconst,Finset.sum_const,smul_eq_mul]
  exact ⟨u,hu,by omega,by omega⟩

theorem rm_small_weight {n k : ℕ} {W : Finset (Cube n)}
    (hk : k ≤ n) (hw : W.Nonempty) (hm : InRM (n-k) n W) (hlt : W.card < 2^(k+1)) :
    ∃ j ≤ k, W.card + 2^j = 2^(k+1) := by
  classical
  have hlo := rm_weight_lower_bound hk hw hm
  rcases hlo.eq_or_lt with he|he
  · exact ⟨k,le_rfl,by rw [←he,pow_succ]; omega⟩
  obtain ⟨p,a,L,hp,hmiss,honto⟩ := rm_empty_projection hw he hlt
  let S := (Finset.univ : Finset (RMVec (p+1))).erase 0
  let F := fun x : Cube n => L (toZMod x - a)
  let B := fun v => W.filter (fun x => F x = v)
  let f := fun v => (B v).card
  have hcard : S.card + 1 = 2^(p+1) := by
    rw [show S = Finset.univ.erase (0 : RMVec (p+1)) from rfl,
        Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
    simp [RMVec]
  have hne : S.Nonempty := ⟨F hw.choose, Finset.mem_erase.mpr
    ⟨hmiss _ hw.choose_spec, Finset.mem_univ _⟩⟩
  have hsum : W.card = ∑ v ∈ S, f v := by
    change W.card = ∑ v ∈ S, (W.filter (fun x => F x = v)).card
    apply Finset.card_eq_sum_card_fiberwise
    exact fun x hx => Finset.mem_erase.mpr ⟨hmiss x hx,Finset.mem_univ _⟩
  have hnon (v) (hv : v ∈ S) : (B v).Nonempty := by
    obtain ⟨x,hx,eq⟩ := honto v (Finset.mem_erase.mp hv).1
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,eq⟩⟩
  have hpk : p ≤ k := by
    have hle : S.card ≤ W.card := by
      rw [hsum]
      simpa using (Finset.sum_le_sum (s := S) (f := fun _ => 1) (g := f)
        (fun v hv => Finset.card_pos.mpr (hnon v hv)))
    have hpow : 2^(p+1) ≤ 2^(k+1) := by omega
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  have hmn (v) (hv : v ∈ S) : InRM (n-(k-p)) n (B v) := by
    rw [show n-(k-p) = n-k+p by omega]
    exact rm_empty_slice hm a L hmiss (Finset.mem_erase.mp hv).1
  have hpow : 2^(p+1) * 2^(k-p) = 2^(k+1) := by
    rw [←pow_add,show p+1+(k-p)=k+1 by omega]
  obtain ⟨u,hu,hlt',eq⟩ := rm_layer_sum S f (2^(k-p)) _ hne hcard
    (fun v hv => rm_weight_lower_bound (by omega : k-p ≤ n) (hnon v hv) (hmn v hv))
    (fun v hv => rm_first_gap (by omega : k-p ≤ n) (hnon v hv) (hmn v hv))
    (by rwa [←hsum,hpow])
  rw [←hsum,hpow] at eq
  rw [mul_comm,←pow_succ] at hlt'
  obtain ⟨j,hj,hj'⟩ := rm_small_weight (k := k-p) (W := B u) (by omega)
    (hnon u hu) (hmn u hu) hlt'
  rw [pow_succ] at hj'
  change f u + 2^j = _ at hj'
  exact ⟨j,by omega,by omega⟩
termination_by k
decreasing_by omega

theorem rm_small_weight_even {n k : ℕ} {W : Finset (Cube n)}
    (hk : 0 < k) (hkn : k ≤ n) (hw : W.Nonempty) (hm : InRM (n-k) n W)
    (hlt : W.card < 2^(k+1)) : ∃ j < k, W.card = 2 * (2^k - 2^j) := by
  have he := hm Finset.univ (by rw [Finset.card_univ,Fintype.card_fin]; omega)
  have hh : Even W.card := by simpa using he
  obtain ⟨j,hj,e⟩ := rm_small_weight hkn hw hm hlt
  rw [pow_succ] at e
  cases j with
  | zero =>
    rw [pow_zero] at e
    obtain ⟨t,ht⟩ := hh
    omega
  | succ j =>
    rw [pow_succ] at e
    exact ⟨j,by omega,by omega⟩

-- AXIOMS
#print axioms rm_missing_triple
#print axioms rm_empty_projection
#print axioms rm_layer_sum
#print axioms rm_small_weight
#print axioms rm_small_weight_even
end GapsVerification
