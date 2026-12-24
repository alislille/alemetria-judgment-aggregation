module

public import KTCoordinates

@[expose] public section

namespace GapsVerification
section
variable {n d r : ℕ} {b : KVec n} {L : KPair d r →ₗ[KBit] KVec n}
  {W : Finset (Cube n)}

lemma normalFormB_period_iff (hi : Function.Injective L) (hb : ktB b L W)
    (hw : W.Nonempty) (u : Cube n) :
    (∀ x, x ∈ W ↔ flip u x ∈ W) ↔ toZMod u ∈ ktH L := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hw
    obtain ⟨p,hp,_⟩ := (hb x).mp hx
    obtain ⟨q,hq,_⟩ := (hb _).mp ((h x).mp hx)
    rw [toZMod_flip,hp,add_assoc] at hq
    let v := q-p
    have hv : toZMod u = L v := by
      rw [show v = q-p from rfl, map_sub, ← add_left_cancel hq, add_sub_cancel_left]
    have hz : v.1 = 0 := by
      apply (kt_radical_iff v).mp
      intro t
      have hf : flip u (ofZMod (b + L t)) = ofZMod (b + L (t+v)) := by
        apply toZMod_inj
        rw [toZMod_flip, kt_of, kt_of, hv, map_add,add_assoc]
      have hh := h (ofZMod (b + L t))
      rw [hf, ktB_eval hi hb, ktB_eval hi hb] at hh
      by_cases e : ktQ t = 1
      · exact (hh.mp e).trans e.symm
      · exact (kt_Q_zero_of_not_one (mt hh.mpr e)).trans (kt_Q_zero_of_not_one e).symm
    exact ⟨v.2, by change L (0,v.2) = toZMod u; rw [hv, ← hz]⟩
  · rintro ⟨z,hz⟩
    change L (0,z) = toZMod u at hz
    have f : ∀ x ∈ W, flip u x ∈ W := by
      intro x hx
      obtain ⟨p,hp,hq⟩ := (hb x).mp hx
      apply (hb _).mpr
      refine ⟨p+(0,z), ?_, ?_⟩
      · rw [toZMod_flip,hp,←hz,map_add,add_assoc]
      · exact ((kt_radical_iff (0,z)).mpr rfl p).trans hq
    exact fun x => ⟨f x, fun h => by simpa [flip_flip] using f _ h⟩

lemma normalFormB_plane (hi : Function.Injective L) (hb : ktB b L W) :
    ∃ P, IsAffinePlane n (2*d+r) P ∧ W ⊆ P ∧ (∀ x, x ∈ P ↔ ktImage b L x) := by
  classical
  let P := Finset.univ.filter (ktImage b L)
  have hp : ∀ x, x ∈ P ↔ ktImage b L x := by simp [P]
  refine ⟨P,kt_plane b L hi ?_ hp, ?_,hp⟩
  · dsimp [KPair, KVec]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, two_mul]
  · intro x hx
    obtain ⟨p,e,_⟩ := (hb x).mp hx
    exact (hp x).mpr ⟨p,e⟩

lemma kt_row (a : KVec d) :
    2 * (∑ y : KVec d, if (∑ i, a i * y i) = 1 then (1:ℕ) else 0) =
      if a = 0 then 0 else 2^d := by
  by_cases ha : a = 0
  · simp [ha]
  rw [if_neg ha]
  obtain ⟨i,hi⟩ : ∃ i, a i = 1 := by
    by_contra! h
    exact ha (funext fun i => kt_Q_zero_of_not_one (h i))
  let f := fun y : KVec d => if (∑ j, a j * y j) = 1 then (1:ℕ) else 0
  let e := Equiv.addRight (Pi.single i (1:KBit) : KVec d)
  have hh (y : KVec d) : f (e y) + f y = 1 := by
    have h : (∑ j, a j * e y j) = (∑ j, a j * y j) + 1 := by
      simp [e, mul_add, Finset.sum_add_distrib, Pi.single_apply, hi]
    unfold f
    rw [h]
    exact (by decide : ∀ z : ZMod 2, (if z+1=1 then (1:ℕ) else 0) +
      (if z=1 then 1 else 0) = 1) _
  change 2 * (∑ y, f y) = _
  have hs : (∑ y, (f (e y) + f y)) = 2^d := by
    simp only [hh, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    simp [KVec,KBit]
  rw [Finset.sum_add_distrib, Equiv.sum_comp e f, ← two_mul] at hs
  exact hs

lemma kt_count (d r : ℕ) :
    2 * (Finset.univ.filter (fun p : KPair d r => ktQ p = 1)).card =
      (2^d-1)*2^d*2^r := by
  have hc : Fintype.card (KVec d) = 2^d := by simp [KVec,KBit]
  have hr : Fintype.card (KVec r) = 2^r := by simp [KVec,KBit]
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ktQ, Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [kt_row]
  have he : (∑ a : KVec d, if a = 0 then (0:ℕ) else 2^d) = (2^d-1)*2^d := by
    have hite (a : KVec d) : (if a = 0 then (0:ℕ) else 2^d) = if a ≠ 0 then 2^d else 0 := by
      by_cases h : a = 0 <;> simp [h]
    simp_rw [hite]
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (fun a : KVec d => a ≠ 0) =
        (Finset.univ : Finset (KVec d)).erase 0 := by ext; simp
    rw [eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc, smul_eq_mul]
  rw [he,mul_comm]

lemma normalFormB_weight (hi : Function.Injective L) (hb : ktB b L W)
    {k : ℕ} (hr : 2*d + r = k+2) :
    W.card = 2^(k+1) - 2^(k+1-d) := by
  have hc : (Finset.univ.filter (fun p : KPair d r => ktQ p = 1)).card = W.card := by
    refine Finset.card_bij (fun p _ => ofZMod (b + L p)) ?_ ?_ ?_
    · intro p hp
      exact (ktB_eval hi hb p).mpr (Finset.mem_filter.mp hp).2
    · intro p _ q _ h
      have hh := congrArg toZMod h
      rw [kt_of,kt_of] at hh
      exact hi (add_left_cancel hh)
    · intro x hx
      obtain ⟨p,hp,hq⟩ := (hb x).mp hx
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,toZMod_inj (by rw [kt_of,hp])⟩
  have h := kt_count d r
  rw [hc, Nat.sub_mul, one_mul, Nat.sub_mul, ← pow_add, ← pow_add, ← pow_add,
    show d+d+r = k+1+1 by omega, show d+r = k+1-d+1 by omega, pow_succ, pow_succ _ (k+1-d)] at h
  omega
end

theorem kt_normalForm_implies_interface (h : KTNormalFormStatement) : KasamiTokuraStatement := by
  intro n k W hk hkn hm hw hlt
  rcases h n k W hk hkn hm hw hlt with
    ⟨b,L,hi,hp⟩ | ⟨d,b,L,hd,hdk,hdm,hi,ha⟩ | ⟨d,b,L,hm2,hd,hd2,hi,hb⟩
  · exact Or.inl (kt_plane b L hi (Module.finrank_fin_fun _) hp)
  · obtain ⟨A,B,hA,hB,hi',hne,he⟩ := normalFormA_planes hi ha
    rw [Nat.add_sub_of_le hdk] at hA hB
    exact Or.inr (Or.inl ⟨A,B,d,hd,hdk,hdm,hA,hB,hne,affine_plane_card hi',he⟩)
  · obtain ⟨P,hP,hs,_⟩ := normalFormB_plane hi hb
    rw [Nat.add_sub_of_le hd2] at hP
    exact Or.inr (Or.inr ⟨hm2,by omega,d,P,ktH L,hd,hd2,hP,hs,
      normalFormB_weight hi hb (by omega),normalFormB_period_finrank hi,
      normalFormB_period_iff hi hb hw⟩)

theorem gaps_from_classical_normal_form (h : KTNormalFormStatement) : GapsStatement :=
  gaps_theorem_conditional (kt_normalForm_implies_interface h)

-- AXIOMS
#print axioms normalFormB_period_iff
#print axioms normalFormB_plane
#print axioms kt_row
#print axioms kt_count
#print axioms normalFormB_weight
#print axioms kt_normalForm_implies_interface
#print axioms gaps_from_classical_normal_form
end GapsVerification
