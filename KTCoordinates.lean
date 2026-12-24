module

public import MainTheorem

@[expose] public section

namespace GapsVerification

abbrev KBit := ZMod 2
abbrev KVec (d : ℕ) := Fin d → KBit
abbrev KPair (d r : ℕ) := (KVec d × KVec d) × KVec r

def ktQ {d r : ℕ} (p : KPair d r) : KBit := ∑ i, p.1.1 i * p.1.2 i

def ktImage {E : Type} [AddCommGroup E] [Module KBit E] {n : ℕ}
    (b : KVec n) (L : E →ₗ[KBit] KVec n) (x : Cube n) : Prop :=
  ∃ p, toZMod x = b + L p

lemma kt_of {n : ℕ} (v : KVec n) : toZMod (ofZMod v) = v :=
  (cubeZModEquiv n).right_inv v

lemma kt_plane {E : Type} [AddCommGroup E] [Module KBit E] {n d : ℕ}
    (b : KVec n) (L : E →ₗ[KBit] KVec n) (hi : Function.Injective L)
    (hd : Module.finrank KBit E = d) {P : Finset (Cube n)}
    (hp : ∀ x, x ∈ P ↔ ktImage b L x) : IsAffinePlane n d P := by
  refine ⟨ofZMod b, LinearMap.range L, (LinearMap.finrank_range_of_inj hi).trans hd, fun x => ?_⟩
  rw [hp, kt_of]
  constructor
  · rintro ⟨p, he⟩
    exact ⟨p, by rw [he, add_sub_cancel_left]⟩
  · rintro ⟨p, he⟩
    exact ⟨p, by rw [he, add_sub_cancel]⟩

def ktA {n d r : ℕ} (b : KVec n) (L : KPair d r →ₗ[KBit] KVec n)
    (W : Finset (Cube n)) : Prop :=
  ∀ x, x ∈ W ↔ ∃ p, toZMod x = b + L p ∧
    ((p.1.1 = 0 ∧ p.1.2 ≠ 0) ∨ (p.1.2 = 0 ∧ p.1.1 ≠ 0))

def ktB {n d r : ℕ} (b : KVec n) (L : KPair d r →ₗ[KBit] KVec n)
    (W : Finset (Cube n)) : Prop :=
  ∀ x, x ∈ W ↔ ∃ p, toZMod x = b + L p ∧ ktQ p = 1

-- Fixed coordinates absorbed into b. The two products in A are written
-- after complementing their input bits. All remaining columns are independent.
def KTNormalFormStatement : Prop :=
  ∀ (n k : ℕ) (W : Finset (Cube n)),
    0 < k → k ≤ n → InRM (n-k) n W → W.Nonempty → W.card < 2^(k+1) →
    (∃ (b : KVec n) (L : KVec k →ₗ[KBit] KVec n),
      Function.Injective L ∧ ∀ x, x ∈ W ↔ ktImage b L x) ∨
    (∃ (d : ℕ) (b : KVec n) (L : KPair d (k-d) →ₗ[KBit] KVec n),
      2 ≤ d ∧ d ≤ k ∧ d ≤ n-k ∧ Function.Injective L ∧ ktA b L W) ∨
    (∃ (d : ℕ) (b : KVec n) (L : KPair d (k+2-2*d) →ₗ[KBit] KVec n),
      2 ≤ n-k ∧ 3 ≤ d ∧ 2*d ≤ k+2 ∧ Function.Injective L ∧ ktB b L W)

section
variable {n d r : ℕ} {b : KVec n} {L : KPair d r →ₗ[KBit] KVec n}
  {W : Finset (Cube n)}

lemma normalFormA_planes (hi : Function.Injective L) (ha : ktA b L W) :
    ∃ A B, IsAffinePlane n (d+r) A ∧ IsAffinePlane n (d+r) B ∧
    IsAffinePlane n r (A ∩ B) ∧ (A ∩ B).Nonempty ∧ W = symmDiff A B := by
  classical
  let U : (KVec d × KVec r) →ₗ[KBit] KVec n :=
    { toFun := fun p => L ((0,p.1),p.2)
      map_add' := by intros; simp [← map_add]
      map_smul' := by intros; simp [← map_smul] }
  let V : (KVec d × KVec r) →ₗ[KBit] KVec n :=
    { toFun := fun p => L ((p.1,0),p.2)
      map_add' := by intros; simp [← map_add]
      map_smul' := by intros; simp [← map_smul] }
  let T := L.comp (LinearMap.inr KBit (KVec d × KVec d) (KVec r))
  let A := Finset.univ.filter (ktImage b U)
  let B := Finset.univ.filter (ktImage b V)
  have ua : ∀ x, x ∈ A ↔ ∃ y z, toZMod x = b + L ((0,y),z) := by
    intro x; simp [A, ktImage, U]
  have vb : ∀ x, x ∈ B ↔ ∃ y z, toZMod x = b + L ((y,0),z) := by
    intro x; simp [B, ktImage, V]
  have inter : ∀ x, x ∈ A ∩ B ↔ ktImage b T x := by
    intro x
    rw [Finset.mem_inter, ua, vb]
    constructor
    · rintro ⟨⟨y,z,e⟩,⟨y',z',e'⟩⟩
      have h := hi (add_left_cancel (e.symm.trans e'))
      simp at h
      exact ⟨z, by change toZMod x = b + L ((0,0),z); rw [e, h.1.2]⟩
    · rintro ⟨z,e⟩
      exact ⟨⟨0,z,e⟩,⟨0,z,e⟩⟩
  have hd : Module.finrank KBit (KVec d × KVec r) = d+r := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  refine ⟨A, B, kt_plane b U ?_ hd (by simp [A]), kt_plane b V ?_ hd (by simp [B]),
    kt_plane b T ?_ (Module.finrank_fin_fun _) inter,
    ⟨ofZMod b, (inter _).mpr ⟨0, by rw [kt_of, map_zero, add_zero]⟩⟩, ?_⟩
  · rintro ⟨x,y⟩ ⟨x',y'⟩ h
    simpa [U] using hi h
  · rintro ⟨x,y⟩ ⟨x',y'⟩ h
    simpa [V] using hi h
  · intro x y h
    exact congrArg Prod.snd (hi h)
  ext x
  rw [ha, Finset.mem_symmDiff, ua, vb]
  constructor
  · rintro ⟨⟨⟨a,c⟩,z⟩,e,h⟩
    change (a = 0 ∧ c ≠ 0) ∨ (c = 0 ∧ a ≠ 0) at h
    rcases h with ⟨rfl,hc⟩|⟨rfl,ha'⟩
    · refine Or.inl ⟨⟨c,z,e⟩,?_⟩
      rintro ⟨y,w,eq⟩
      exact hc (congrArg (fun p => p.1.2) (hi (add_left_cancel (e.symm.trans eq))))
    · refine Or.inr ⟨⟨a,z,e⟩,?_⟩
      rintro ⟨y,w,eq⟩
      exact ha' (congrArg (fun p => p.1.1) (hi (add_left_cancel (e.symm.trans eq))))
  · rintro (⟨⟨c,z,e⟩,h⟩|⟨⟨a,z,e⟩,h⟩)
    · exact ⟨((0,c),z), e, Or.inl ⟨rfl, fun (hc : c = 0) => h ⟨0,z,by rw [e,hc]⟩⟩⟩
    · exact ⟨((a,0),z), e, Or.inr ⟨rfl, fun (ha' : a = 0) => h ⟨0,z,by rw [e,ha']⟩⟩⟩

lemma ktB_eval (hi : Function.Injective L) (hb : ktB b L W) (p : KPair d r) :
    ofZMod (b + L p) ∈ W ↔ ktQ p = 1 := by
  rw [hb, kt_of]
  constructor
  · rintro ⟨q,e,h⟩
    rwa [hi (add_left_cancel e)]
  · exact fun h => ⟨p,rfl,h⟩

lemma kt_free (L : KPair d r →ₗ[KBit] KVec n) (hi : Function.Injective L) :
    Function.Injective (L.comp (LinearMap.inr KBit (KVec d × KVec d) (KVec r))) :=
  fun _ _ h => congrArg Prod.snd (hi h)

def ktH (L : KPair d r →ₗ[KBit] KVec n) :=
  LinearMap.range (L.comp (LinearMap.inr KBit (KVec d × KVec d) (KVec r)))

lemma normalFormB_period_finrank (hi : Function.Injective L) :
    Module.finrank KBit (ktH L) = r :=
  (LinearMap.finrank_range_of_inj (kt_free L hi)).trans (Module.finrank_fin_fun _)

lemma normalFormB_period_order (hi : Function.Injective L) : Nat.card (ktH L) = 2^r := by
  classical
  letI := Fintype.ofFinite (ktH L)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := KBit), normalFormB_period_finrank hi]
  simp [KBit]

lemma kt_Q_zero_of_not_one {a : KBit} (h : a ≠ 1) : a = 0 :=
  ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a).resolve_right h

lemma kt_radical_iff (v : KPair d r) :
    (∀ p, ktQ (p+v) = ktQ p) ↔ v.1 = 0 := by
  constructor
  · intro h
    have hv : ktQ v = 0 := by simpa [ktQ] using h 0
    have h1 (i : Fin d) : v.1.1 i = 0 := by
      have hh := h ((0,Pi.single i 1),0)
      simp [ktQ, mul_add, Finset.sum_add_distrib, Pi.single_apply] at hh
      unfold ktQ at hv
      rwa [hv,add_zero] at hh
    have h2 (i : Fin d) : v.1.2 i = 0 := by
      have hh := h ((Pi.single i 1,0),0)
      simp [ktQ, add_mul, Finset.sum_add_distrib, Pi.single_apply] at hh
      unfold ktQ at hv
      rwa [hv,add_zero] at hh
    exact Prod.ext (funext h1) (funext h2)
  · intro h p
    simp [ktQ,h]
end

-- AXIOMS
#print axioms kt_of
#print axioms kt_plane
#print axioms normalFormA_planes
#print axioms ktB_eval
#print axioms kt_free
#print axioms normalFormB_period_finrank
#print axioms normalFormB_period_order
#print axioms kt_Q_zero_of_not_one
#print axioms kt_radical_iff
end GapsVerification
