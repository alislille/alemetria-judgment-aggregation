module

public import RMLift

@[expose] public section
namespace GapsVerification
lemma rm_max_layer {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (L T : ℕ) (hn : S.Nonempty) (hc : S.card+1 = T)
    (hl : ∀ v ∈ S, L ≤ f v) (hg : ∀ v ∈ S, 2*f v < 3*L → f v = L)
    (hs : (∑ v ∈ S, f v) < T*L) :
    ∃ u ∈ S, (∀ v ∈ S.erase u, f v = L) ∧ f u < 2*L ∧ (∑ v ∈ S, f v) + 2*L = T*L + f u := by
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
  exact ⟨u,hu,hconst,by omega,by omega⟩


def rmSlice {n q : ℕ} (W : Finset (Cube n)) (a : RMVec n)
    (L : RMVec n →ₗ[ZMod 2] RMVec q) (v : RMVec q) :=
  W.filter (fun x => L (toZMod x - a) = v)
theorem rm_layers {n k j : ℕ} {W : Finset (Cube n)}
    (hk : k ≤ n) (hm : InRM (n-k) n W) (he : 2^k < W.card)
    (hsize : W.card + 2^(j+1) = 2^(k+1)) :
    ∃ (p : ℕ) (a : RMVec n) (L : RMVec n →ₗ[ZMod 2] RMVec (p+1)) (u : RMVec (p+1)),
      0 < p ∧ p ≤ k ∧ u ≠ 0 ∧ (∀ x ∈ W, L (toZMod x - a) ≠ 0) ∧
      Function.Surjective L ∧ j+1 ≤ k-p ∧
      (rmSlice W a L u).card + 2^(j+1) = 2*2^(k-p) ∧
      (∀ v, v ≠ 0 → v ≠ u → IsAffinePlane n (k-p) (rmSlice W a L v)) ∧
      (j+1 = k-p → IsAffinePlane n (k-p) (rmSlice W a L u)) := by
  classical
  have hw := Finset.card_pos.mp (Nat.zero_lt_of_lt he)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have hlt : W.card < 2^(k+1) := by omega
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
  obtain ⟨u,hu,hconst,hlt',eq⟩ := rm_max_layer S f (2^(k-p)) _ hne hcard
    (fun v hv => rm_weight_lower_bound (by omega : k-p ≤ n) (hnon v hv) (hmn v hv))
    (fun v hv => rm_first_gap (by omega : k-p ≤ n) (hnon v hv) (hmn v hv))
    (by rwa [←hsum,hpow])
  rw [←hsum,hpow] at eq
  have h1 : 2^(k-p) ≤ f u := rm_weight_lower_bound (by omega : k-p ≤ n) (hnon _ hu) (hmn _ hu)
  have h2 : 2^(j+1) ≤ 2^(k-p) := by omega
  have hd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  refine ⟨p,a,L,u,hp,hpk,(Finset.mem_erase.mp hu).1,hmiss,?_,hd,?_,?_,?_⟩
  · intro v
    by_cases h : v = 0
    · exact ⟨0,by rw [map_zero,h]⟩
    obtain ⟨x,_,hx⟩ := honto v h
    exact ⟨_,hx⟩
  · change f u + _ = _; omega
  · intro v hv hne'
    have hv' : v ∈ S := Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩
    exact rm_minimum_plane (by omega : k-p ≤ n) (hnon v hv') (hmn v hv')
      (hconst v (Finset.mem_erase.mpr ⟨hne',hv'⟩))
  · intro h
    apply rm_minimum_plane (by omega : k-p ≤ n) (hnon _ hu) (hmn _ hu)
    change f u = _
    rw [h] at hsize
    omega

-- AXIOMS
#print axioms rm_max_layer
#print axioms rm_layers
end GapsVerification
