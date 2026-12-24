module

public import Minimum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Affine Geometry on the Binary Cube and Minimal Trade Structure (Lemma 2)

This module equips `Cube n := Fin n → Bool` with an affine space structure
over `ZMod 2`, defines coordinate projections and Walsh characters, and proves
Lemma 2 of Blinkova (2026): any nonzero `[t]`-trade of minimal volume `2^{k-1}`
(`twiceVolume g = 2^k`) has an affine `k`-plane as its support, values in `{0, 1, -1}`,
unique sign up to global negation on that support, and cancellation count `0`,
`|C|/2`, or `|C|` on any nonempty intersection `C` of two minimal supports.
-/

namespace GapsVerification
open scoped BigOperators

section ZModEquiv

def boolToZMod (b : Bool) : ZMod 2 := if b then 1 else 0
def zmodToBool (z : ZMod 2) : Bool := decide (z = 1)

lemma zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b := by
  cases b <;> decide

lemma boolToZMod_zmodToBool (z : ZMod 2) : boolToZMod (zmodToBool z) = z := by
  exact (by decide : ∀ t : ZMod 2, boolToZMod (zmodToBool t) = t) z

lemma boolToZMod_xor (a b : Bool) :
    boolToZMod (Bool.xor a b) = boolToZMod a + boolToZMod b := by
  cases a <;> cases b <;> decide

def toZMod {n : ℕ} (x : Cube n) : Fin n → ZMod 2 := fun i => boolToZMod (x i)
def ofZMod {n : ℕ} (v : Fin n → ZMod 2) : Cube n := fun i => zmodToBool (v i)

def cubeZModEquiv (n : ℕ) : Cube n ≃ (Fin n → ZMod 2) where
  toFun := toZMod
  invFun := ofZMod
  left_inv x := funext fun i => zmodToBool_boolToZMod (x i)
  right_inv v := funext fun i => boolToZMod_zmodToBool (v i)

lemma toZMod_flip {n : ℕ} (u x : Cube n) :
    toZMod (flip u x) = toZMod x + toZMod u := by
  ext i
  exact boolToZMod_xor (x i) (u i)

lemma toZMod_inj {n : ℕ} {x y : Cube n} (h : toZMod x = toZMod y) : x = y :=
  (cubeZModEquiv n).injective h

lemma zmod2_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  funext i
  exact (by decide : ∀ t : ZMod 2, t + t = 0) (v i)

lemma zmod2_sub_eq_add {n : ℕ} (v w : Fin n → ZMod 2) : v - w = v + w := by
  funext i
  exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (v i) (w i)

end ZModEquiv

section AffinePlanes

/-- Dimension of a linear subspace of the binary coordinate space. -/
noncomputable def submoduleFinrank (n : ℕ) (H : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) H

def IsAffinePlane (n d : ℕ) (A : Finset (Cube n)) : Prop :=
  ∃ (x₀ : Cube n) (U : Submodule (ZMod 2) (Fin n → ZMod 2)),
    submoduleFinrank n U = d ∧
    ∀ x : Cube n, x ∈ A ↔ toZMod x - toZMod x₀ ∈ U

def support {n : ℕ} (g : Cube n → ℤ) : Finset (Cube n) :=
  Finset.univ.filter (fun x => g x ≠ 0)

def oddSupport {n : ℕ} (g : Cube n → ℤ) : Finset (Cube n) :=
  Finset.univ.filter (fun x => g x % 2 ≠ 0)

lemma mem_support {n : ℕ} {g : Cube n → ℤ} {x : Cube n} :
    x ∈ support g ↔ g x ≠ 0 := by
  simp [support]

lemma mem_oddSupport {n : ℕ} {g : Cube n → ℤ} {x : Cube n} :
    x ∈ oddSupport g ↔ g x % 2 ≠ 0 := by
  simp [oddSupport]

lemma affine_plane_card {n d : ℕ} {A : Finset (Cube n)} (hA : IsAffinePlane n d A) :
    A.card = 2 ^ d := by
  rcases hA with ⟨x₀, U, hdim, hmem⟩
  change Module.finrank (ZMod 2) U = d at hdim
  classical
  letI : Fintype U := Fintype.ofFinite U
  have hcardU : Fintype.card U = 2 ^ d := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    simpa [ZMod.card, hdim] using h
  have hbij : A.card = Fintype.card U := by
    change A.card = (Finset.univ : Finset U).card
    refine Finset.card_bij (fun x hx => ⟨toZMod x - toZMod x₀, (hmem x).mp hx⟩) ?_ ?_ ?_
    · intro x _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ heq
      have h1 : toZMod x₁ - toZMod x₀ = toZMod x₂ - toZMod x₀ := congrArg Subtype.val heq
      apply toZMod_inj
      calc toZMod x₁ = (toZMod x₁ - toZMod x₀) + toZMod x₀ := by abel
        _ = (toZMod x₂ - toZMod x₀) + toZMod x₀ := by rw [h1]
        _ = toZMod x₂ := by abel
    · rintro ⟨v, hv⟩ _
      refine ⟨ofZMod (v + toZMod x₀), ?_, ?_⟩
      · rw [hmem]
        change toZMod (ofZMod (v + toZMod x₀)) - toZMod x₀ ∈ U
        rw [show toZMod (ofZMod (v + toZMod x₀)) = v + toZMod x₀ from (cubeZModEquiv n).right_inv _, add_sub_cancel_right]
        exact hv
      · ext i
        change (toZMod (ofZMod (v + toZMod x₀)) - toZMod x₀) i = v i
        rw [show toZMod (ofZMod (v + toZMod x₀)) = v + toZMod x₀ from (cubeZModEquiv n).right_inv _, add_sub_cancel_right]
  rw [hbij, hcardU]

lemma affine_plane_inter {n d₁ d₂ : ℕ} {A B : Finset (Cube n)}
    (hA : IsAffinePlane n d₁ A) (hB : IsAffinePlane n d₂ B)
    (hne : (A ∩ B).Nonempty) :
    ∃ d, d ≤ d₁ ∧ d ≤ d₂ ∧ IsAffinePlane n d (A ∩ B) := by
  rcases hA with ⟨x₁, U, hd₁, hmemA⟩
  rcases hB with ⟨x₂, V, hd₂, hmemB⟩
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Finset.mem_inter, hmemA, hmemB] at hx₀
  refine ⟨Module.finrank (ZMod 2) ↥(U ⊓ V), ?_, ?_, x₀, U ⊓ V, rfl, ?_⟩
  · calc Module.finrank (ZMod 2) ↥(U ⊓ V)
        ≤ Module.finrank (ZMod 2) U := Submodule.finrank_mono inf_le_left
      _ = d₁ := hd₁
  · calc Module.finrank (ZMod 2) ↥(U ⊓ V)
        ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono inf_le_right
      _ = d₂ := hd₂
  · intro x
    rw [Finset.mem_inter, hmemA, hmemB, Submodule.mem_inf]
    have hU : toZMod x - toZMod x₁ ∈ U ↔ toZMod x - toZMod x₀ ∈ U := by
      have heq : toZMod x - toZMod x₁ = (toZMod x - toZMod x₀) + (toZMod x₀ - toZMod x₁) := by
        abel
      rw [heq]
      constructor
      · intro h
        have := U.sub_mem h hx₀.1
        simpa using this
      · intro h
        exact U.add_mem h hx₀.1
    have hV : toZMod x - toZMod x₂ ∈ V ↔ toZMod x - toZMod x₀ ∈ V := by
      have heq : toZMod x - toZMod x₂ = (toZMod x - toZMod x₀) + (toZMod x₀ - toZMod x₂) := by
        abel
      rw [heq]
      constructor
      · intro h
        have := V.sub_mem h hx₀.2
        simpa using this
      · intro h
        exact V.add_mem h hx₀.2
    rw [hU, hV]

lemma affine_plane_period_iff {n : ℕ} {A : Finset (Cube n)} {x₀ : Cube n}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hmem : ∀ x : Cube n, x ∈ A ↔ toZMod x - toZMod x₀ ∈ U) (u : Cube n) :
    (∀ x : Cube n, x ∈ A ↔ flip u x ∈ A) ↔ toZMod u ∈ U := by
  constructor
  · intro hp
    have hx₀ : x₀ ∈ A := by rw [hmem, sub_self]; exact U.zero_mem
    have hfx₀ := (hp x₀).mp hx₀
    rw [hmem, toZMod_flip, add_sub_cancel_left] at hfx₀
    exact hfx₀
  · intro hu x
    rw [hmem, hmem, toZMod_flip]
    have heq : (toZMod x + toZMod u) - toZMod x₀ = (toZMod x - toZMod x₀) + toZMod u := by abel
    rw [heq]
    constructor
    · intro h
      exact U.add_mem h hu
    · intro h
      have := U.sub_mem h hu
      simpa using this

end AffinePlanes

section WalshCharacters

def bitSign (b : Bool) : ℤ := if b then (-1 : ℤ) else 1

lemma bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> decide

lemma bitSign_xor (a b : Bool) : bitSign (Bool.xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> decide

def chi {n : ℕ} (I : Finset (Fin n)) (x : Cube n) : ℤ :=
  ∏ i ∈ I, bitSign (x i)

lemma chi_empty {n : ℕ} (x : Cube n) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

lemma chi_sq {n : ℕ} (I : Finset (Fin n)) (x : Cube n) : chi I x * chi I x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  simp [bitSign_sq]

lemma chi_flip {n : ℕ} (I : Finset (Fin n)) (u x : Cube n) :
    chi I (flip u x) = chi I u * chi I x := by
  unfold chi flip
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bitSign_xor, mul_comm]

lemma chi_mul_chi {n : ℕ} (I J : Finset (Fin n)) (x : Cube n) :
    chi I x * chi J x = chi (symmDiff I J) x := by
  classical
  have hdIJ : Disjoint (I \ J) (J \ I) := by
    rw [Finset.disjoint_left]
    exact fun _ hi hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  unfold chi
  conv_lhs =>
    lhs
    rw [← Finset.prod_inter_mul_prod_sdiff I J]
  conv_lhs =>
    rhs
    rw [← Finset.prod_inter_mul_prod_sdiff J I, Finset.inter_comm J I]
  have hmul :
      (∏ i ∈ I ∩ J, bitSign (x i)) * (∏ i ∈ I \ J, bitSign (x i)) *
      ((∏ i ∈ I ∩ J, bitSign (x i)) * (∏ i ∈ J \ I, bitSign (x i))) =
      ((∏ i ∈ I ∩ J, bitSign (x i)) * (∏ i ∈ I ∩ J, bitSign (x i))) *
      ((∏ i ∈ I \ J, bitSign (x i)) * (∏ i ∈ J \ I, bitSign (x i))) := by ring
  rw [hmul]
  have hsq : (∏ i ∈ I ∩ J, bitSign (x i)) * (∏ i ∈ I ∩ J, bitSign (x i)) = 1 :=
    chi_sq (I ∩ J) x
  rw [hsq, one_mul, ← Finset.prod_union hdIJ]
  rfl

lemma chi_flip_single {n : ℕ} (i : Fin n) (I : Finset (Fin n)) (x : Cube n) :
    chi I (flip (fun j => decide (j = i)) x) =
    (if i ∈ I then (-1 : ℤ) else 1) * chi I x := by
  rw [chi_flip]
  congr 1
  unfold chi
  by_cases hi : i ∈ I
  · rw [if_pos hi, ← Finset.mul_prod_erase I _ hi]
    have hhead : bitSign (decide (i = i)) = -1 := by simp [bitSign]
    have htail : (∏ j ∈ I.erase i, bitSign (decide (j = i))) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [bitSign, hne]
    rw [hhead, htail, mul_one]
  · rw [if_neg hi]
    apply Finset.prod_eq_one
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [bitSign, hne]

lemma sum_chi_eq {n : ℕ} (I : Finset (Fin n)) :
    (∑ x : Cube n, chi I x) = if I = ∅ then (2 : ℤ) ^ n else 0 := by
  classical
  by_cases hI : I = ∅
  · subst hI
    simp [chi_empty, Fintype.card_fun, Fintype.card_bool]
  · rw [if_neg hI]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    let u : Cube n := fun j => decide (j = i)
    have hsum : (∑ x : Cube n, chi I (flip u x)) = ∑ x : Cube n, chi I x := sum_flip u _
    have hneg : (∑ x : Cube n, chi I (flip u x)) = - ∑ x : Cube n, chi I x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [chi_flip_single i I x, if_pos hi]
      ring
    omega

-- Orthogonality in the other direction: sum over all coordinate subsets.
lemma chi_dual_ortho {n : ℕ} (x y : Cube n) :
    (∑ I : Finset (Fin n), chi I x * chi I y) =
      if x = y then (2 : ℤ) ^ n else 0 := by
  classical
  have hpowerset : (Finset.univ : Finset (Fin n)).powerset =
      (Finset.univ : Finset (Finset (Fin n))) := by
    ext I
    simp
  have hprod : (∑ I : Finset (Fin n), chi I x * chi I y) =
      ∏ i : Fin n, (1 + bitSign (x i) * bitSign (y i)) := by
    rw [Finset.prod_one_add, hpowerset]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold chi
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hxy : x = y
  · subst y
    simp [bitSign_sq, Fintype.card_fin]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push_neg at h
      exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [bitSign]

lemma chi_ortho {n : ℕ} (I J : Finset (Fin n)) :
    (∑ x : Cube n, chi I x * chi J x) = if I = J then (2 : ℤ) ^ n else 0 := by
  have h : (∑ x : Cube n, chi I x * chi J x) = ∑ x : Cube n, chi (symmDiff I J) x := by
    refine Finset.sum_congr rfl ?_
    intro x _
    exact chi_mul_chi I J x
  have hiff : symmDiff I J = ∅ ↔ I = J := symmDiff_eq_bot
  simp only [h, sum_chi_eq, hiff]

lemma trade_chi_sum_eq_zero {n k : ℕ} {g : Cube n → ℤ}
    (hg : IsTrade k g) {I : Finset (Fin n)} (hcard : I.card < k) :
    (∑ x : Cube n, g x * chi I x) = 0 := by
  classical
  let canon (x : Cube n) : Cube n := fun j => if j ∈ I then x j else false
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Cube n)) canon (fun x => g x * chi I x)
  rw [← hfib]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : ∀ j : Fin n, j ∉ I → a j = false
  · have hfilt : Finset.univ.filter (fun x : Cube n => canon x = a) =
        Finset.univ.filter (fun x : Cube n => ∀ i ∈ I, x i = a i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx i hi
        have := congrFun hx i
        simpa [canon, hi] using this
      · intro hx
        funext j
        by_cases hj : j ∈ I
        · simpa [canon, hj] using hx j hj
        · simpa [canon, hj] using (ha j hj).symm
    rw [hfilt]
    have hconst :
        (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ I, x i = a i), g x * chi I x) =
        (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ I, x i = a i), g x) * chi I a := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxi := (Finset.mem_filter.mp hx).2
      have hchi : chi I x = chi I a := by
        unfold chi
        refine Finset.prod_congr rfl fun i hi => by rw [hxi i hi]
      rw [hchi]
    rw [hconst, hg I a hcard, zero_mul]
  · apply Finset.sum_eq_zero
    intro x hx
    have hxa := (Finset.mem_filter.mp hx).2
    exfalso
    apply ha
    intro j hj
    have := congrFun hxa j
    simpa [canon, hj] using this

end WalshCharacters

section CoordinateProjection

def proj {n : ℕ} (I : Finset (Fin n)) (g : Cube n → ℤ) (y : Cube I.card) : ℤ :=
  let e := (I.orderIsoOfFin rfl).toEquiv
  ∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ idx : Fin I.card, x (e idx).1 = y idx), g x

lemma proj_is_trade {n k : ℕ} (I : Finset (Fin n)) {g : Cube n → ℤ} (hg : IsTrade k g) :
    IsTrade k (proj I g) := by
  classical
  intro S b hS
  let e := (I.orderIsoOfFin rfl).toEquiv
  let S' : Finset (Fin n) := S.image (fun idx => (e idx).1)
  have hcard : S'.card < k := by
    calc S'.card ≤ S.card := Finset.card_image_le
      _ < k := hS
  let b' : Cube n := fun i =>
    if h : i ∈ I then b (e.symm ⟨i, h⟩) else false
  refine Eq.trans ?_ (hg S' b' hcard)
  unfold proj
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, hxy⟩ i hi
      rcases Finset.mem_image.mp hi with ⟨idx, hidx, rfl⟩
      rw [hxy idx, hy idx hidx]
      simp [b', (e idx).2]
    · intro hx
      refine ⟨fun idx => x (e idx).1, ?_, fun _ => rfl⟩
      intro idx hidx
      have := hx (e idx).1 (Finset.mem_image_of_mem _ hidx)
      simpa [b', (e idx).2] using this
  · intro y₁ _ y₂ _ hne
    apply Finset.disjoint_left.mpr
    intro x hx₁ hx₂
    apply hne
    funext idx
    have h1 := (Finset.mem_filter.mp hx₁).2 idx
    have h2 := (Finset.mem_filter.mp hx₂).2 idx
    exact h1.symm.trans h2

lemma proj_twiceVolume_le {n : ℕ} (I : Finset (Fin n)) (g : Cube n → ℤ) :
    twiceVolume (proj I g) ≤ twiceVolume g := by
  classical
  let e := (I.orderIsoOfFin rfl).toEquiv
  unfold twiceVolume proj
  calc ∑ y : Cube I.card, |∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ idx, x (e idx).1 = y idx), g x|
      ≤ ∑ y : Cube I.card, ∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ idx, x (e idx).1 = y idx), |g x| := by
        refine Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Cube n, |g x| := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_eq']
          exact ⟨fun _ => trivial, fun _ => ⟨fun idx => x (e idx).1, fun _ => rfl⟩⟩
        · intro y₁ _ y₂ _ hne
          apply Finset.disjoint_left.mpr
          intro x hx₁ hx₂
          apply hne
          funext idx
          exact ((Finset.mem_filter.mp hx₁).2 idx).symm.trans ((Finset.mem_filter.mp hx₂).2 idx)

lemma proj_twiceVolume_eq_of_injOn {n : ℕ} (I : Finset (Fin n)) (g : Cube n → ℤ)
    (hinj : Set.InjOn (fun x : Cube n => fun idx : Fin I.card => x ((I.orderIsoOfFin rfl).toEquiv idx).1)
      (support g : Set (Cube n))) :
    twiceVolume (proj I g) = twiceVolume g := by
  classical
  let e := (I.orderIsoOfFin rfl).toEquiv
  let restrict : Cube n → Cube I.card := fun x idx => x (e idx).1
  unfold twiceVolume proj
  have hfib : (∑ x : Cube n, |g x|) =
      ∑ y : Cube I.card, ∑ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), |g x| := by
    rw [Finset.sum_fiberwise]
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro y _
  have heq_filt :
      Finset.univ.filter (fun x : Cube n => ∀ idx, x (e idx).1 = y idx) =
      Finset.univ.filter (fun x : Cube n => restrict x = y) := by
    ext x
    simp [restrict, funext_iff]
  dsimp only
  rw [heq_filt]
  by_cases hne : ∃ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), g x ≠ 0
  · obtain ⟨x₀, hx₀, hgx₀⟩ := hne
    have hsingle : ∀ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), x ≠ x₀ → g x = 0 := by
      intro x hx hxx₀
      by_contra hgx
      apply hxx₀
      apply hinj (mem_support.mpr hgx) (mem_support.mpr hgx₀)
      exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm
    have hs1 : (∑ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), g x) = g x₀ :=
      Finset.sum_eq_single x₀ (fun x hx hne => hsingle x hx hne) (fun h => absurd hx₀ h)
    have hs2 : (∑ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), |g x|) = |g x₀| :=
      Finset.sum_eq_single x₀ (fun x hx hne => by simp [hsingle x hx hne]) (fun h => absurd hx₀ h)
    rw [hs1, hs2]
  · push_neg at hne
    have hs1 : (∑ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), g x) = 0 :=
      Finset.sum_eq_zero fun x hx => hne x hx
    have hs2 : (∑ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), |g x|) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hne x hx]
    rw [hs1, hs2, abs_zero]

end CoordinateProjection

section Lemma2_MinimalTrade

lemma trade_dim_le {n k : ℕ} {g : Cube n → ℤ} (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0) :
    k ≤ n := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hx⟩ := hn
  have hcard : (Finset.univ : Finset (Fin n)).card < k := by simpa using hlt
  have hz := hg Finset.univ x hcard
  have hfilt : Finset.univ.filter (fun y : Cube n => ∀ i ∈ (Finset.univ : Finset (Fin n)), y i = x i) = {x} := by
    ext y
    simp [funext_iff]
  rw [hfilt, Finset.sum_singleton] at hz
  exact hx hz

lemma int_sq_eq_one {x : ℤ} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have h0 : (x - 1) * (x + 1) = 0 := by
    calc (x - 1) * (x + 1) = x * x - 1 := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := by norm_num
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; omega
  · right; omega

lemma int_sq_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₀ : ℤ) (ai : ι → ℤ) (h : a₀ * a₀ + ∑ idx : ι, ai idx * ai idx = 1) :
    (a₀ = 1 ∧ ∀ idx, ai idx = 0) ∨
    (a₀ = -1 ∧ ∀ idx, ai idx = 0) ∨
    (a₀ = 0 ∧ ∃ idx₀ : ι, (ai idx₀ = 1 ∨ ai idx₀ = -1) ∧ ∀ idx ≠ idx₀, ai idx = 0) := by
  have hsq_nonneg : ∀ z : ℤ, 0 ≤ z * z := fun z => mul_self_nonneg z
  have hsum_nonneg : 0 ≤ ∑ idx : ι, ai idx * ai idx :=
    Finset.sum_nonneg fun idx _ => hsq_nonneg (ai idx)
  by_cases ha0 : a₀ = 0
  · right; right
    refine ⟨ha0, ?_⟩
    rw [ha0, zero_mul, zero_add] at h
    have hne0 : (∑ idx : ι, ai idx * ai idx) ≠ 0 := by omega
    obtain ⟨idx₀, _, hidx₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hle1 : ai idx₀ * ai idx₀ ≤ 1 := by
      have hsingle := Finset.single_le_sum (s := Finset.univ) (f := fun idx => ai idx * ai idx)
        (fun idx _ => hsq_nonneg (ai idx)) (Finset.mem_univ idx₀)
      omega
    have hpos : 0 < ai idx₀ * ai idx₀ := lt_of_le_of_ne (hsq_nonneg (ai idx₀)) (Ne.symm hidx₀)
    have heq1 : ai idx₀ * ai idx₀ = 1 := by omega
    refine ⟨idx₀, int_sq_eq_one heq1, ?_⟩
    intro idx hne
    have hpair : ai idx₀ * ai idx₀ + ai idx * ai idx ≤ 1 := by
      have hsub : ({idx₀, idx} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hsq_nonneg (ai j))
      rw [Finset.sum_pair (Ne.symm hne)] at hs
      omega
    have h0 : ai idx * ai idx = 0 := by nlinarith [hsq_nonneg (ai idx)]
    exact mul_self_eq_zero.mp h0
  · have ha0_pos : 0 < a₀ * a₀ := mul_self_pos.mpr ha0
    have ha0_eq1 : a₀ * a₀ = 1 := by omega
    have hsum0 : ∑ idx : ι, ai idx * ai idx = 0 := by omega
    have hall0 : ∀ idx, ai idx = 0 := by
      intro idx
      have hle := Finset.single_le_sum (s := Finset.univ) (f := fun j => ai j * ai j)
        (fun j _ => hsq_nonneg (ai j)) (Finset.mem_univ idx)
      have h0 : ai idx * ai idx = 0 := by nlinarith [hsq_nonneg (ai idx)]
      exact mul_self_eq_zero.mp h0
    have ha0_pm : a₀ = 1 ∨ a₀ = -1 := int_sq_eq_one ha0_eq1
    rcases ha0_pm with rfl | rfl
    · exact Or.inl ⟨rfl, hall0⟩
    · exact Or.inr (Or.inl ⟨rfl, hall0⟩)

end Lemma2_MinimalTrade

lemma symmDiff_card_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : symmDiff A B = (A ∪ B) \ (A ∩ B) := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  have hle := Finset.card_le_card (Finset.inter_subset_union (s := A) (t := B))
  rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_union]
  have hcu := Finset.card_union_add_card_inter A B
  omega

#print axioms zmodToBool_boolToZMod
#print axioms boolToZMod_zmodToBool
#print axioms boolToZMod_xor
#print axioms toZMod_flip
#print axioms toZMod_inj
#print axioms zmod2_add_self
#print axioms zmod2_sub_eq_add
#print axioms mem_support
#print axioms mem_oddSupport
#print axioms affine_plane_card
#print axioms affine_plane_inter
#print axioms affine_plane_period_iff
#print axioms bitSign_sq
#print axioms bitSign_xor
#print axioms chi_empty
#print axioms chi_sq
#print axioms chi_flip
#print axioms chi_mul_chi
#print axioms chi_flip_single
#print axioms sum_chi_eq
#print axioms chi_dual_ortho
#print axioms chi_ortho
#print axioms trade_chi_sum_eq_zero
#print axioms proj_is_trade
#print axioms proj_twiceVolume_le
#print axioms proj_twiceVolume_eq_of_injOn
#print axioms trade_dim_le
#print axioms int_sq_eq_one
#print axioms int_sq_sum_eq_one
#print axioms symmDiff_card_eq
end GapsVerification
