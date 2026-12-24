module

public import RMGap

@[expose] public section

namespace GapsVerification

abbrev RMVec (n : ℕ) := Fin n → ZMod 2

section
variable {n m : ℕ} {W : Finset (Cube n)}

lemma anf_linear_moment {F : Cube n → ZMod 2} (hf : anfDegLe m F)
    (I : Finset (Fin n)) (hI : m+1 < I.card) :
    (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j, j ∉ I → x j = false),
      F x • toZMod x) = 0 := by
  let face := fun (J : Finset (Fin n)) =>
    Finset.univ.filter (fun x : Cube n => ∀ j, j ∉ J → x j = false)
  funext i
  rw [Finset.sum_apply]
  change (∑ x ∈ face I, F x * boolToZMod (x i)) = 0
  have he : (face I).filter (fun x => x i = false) = face (I.erase i) := by
    ext x
    simp only [face,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    constructor
    · rintro ⟨h,hi⟩ j hj
      by_cases hji : j = i
      · rwa [hji]
      · exact h j (fun t => hj ⟨hji,t⟩)
    · intro h
      exact ⟨fun j hj => h j (fun t => hj t.2),h i (fun t => t.1 rfl)⟩
  have hl : m < (I.erase i).card := by
    by_cases h : i ∈ I
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hsum : (∑ x ∈ face I, F x) = 0 := hf I (by omega)
  have he' : (∑ x ∈ face (I.erase i), F x) = 0 := hf _ hl
  have hs := Finset.sum_filter_add_sum_filter_not (face I) (fun x => x i = false) F
  rw [he,he',hsum,zero_add,Finset.sum_filter] at hs
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hs
  cases h : x i <;> simp [boolToZMod,h]

theorem rm_cut (hm : InRM m n W) (a : RMVec n) (L : RMVec n →ₗ[ZMod 2] ZMod 2) :
    InRM (m+1) n (W.filter (fun x => L (toZMod x - a) = 0)) := by
  let F := fun x => if x ∈ W then (1 : ZMod 2) else 0
  have hf : anfDegLe m F := (inRM_iff_anfDegLe _ _ _).mp hm
  rw [inRM_iff_anfDegLe]
  intro I hI
  let S := Finset.univ.filter (fun x : Cube n => ∀ j, j ∉ I → x j = false)
  have he (x : Cube n) : (if x ∈ W.filter (fun x => L (toZMod x - a) = 0)
        then (1 : ZMod 2) else 0) =
      F x * (1 + L a) - L (F x • toZMod x) := by
    simp only [map_smul,smul_eq_mul,Finset.mem_filter,map_sub]
    by_cases h : x ∈ W
    · simp only [F,h,if_true,one_mul,true_and]
      rw [show (1:ZMod 2) + L a - L (toZMod x) = 1 - (L (toZMod x) - L a) by abel]
      exact (by decide : ∀ z : ZMod 2, (if z = 0 then 1 else 0) = 1-z) _
    · simp [F,h]
  have hf0 : (∑ x ∈ S, F x) = 0 := hf I (by omega)
  unfold anfCoeff
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← map_sum,anf_linear_moment hf I hI,
    map_zero,hf0,zero_mul,sub_zero]

theorem rm_cuts {p : ℕ} (hm : InRM m n W) (a : RMVec n)
    (L : RMVec n →ₗ[ZMod 2] RMVec p) :
    InRM (m+p) n (W.filter (fun x => L (toZMod x - a) = 0)) := by
  suffices ∀ S : Finset (Fin p),
      InRM (m+S.card) n (W.filter (fun x => ∀ i ∈ S, L (toZMod x - a) i = 0)) by
    simpa [funext_iff] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hm
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,← add_assoc]
    have h := rm_cut ih a ((LinearMap.proj i).comp L)
    have eq : W.filter (fun x => ∀ j ∈ insert i S, L (toZMod x - a) j = 0) =
        (W.filter (fun x => ∀ j ∈ S, L (toZMod x - a) j = 0)).filter
          (fun x => ((LinearMap.proj i).comp L) (toZMod x - a) = 0) := by
      ext; simp [and_assoc,and_left_comm,and_comm]
    rwa [eq]

def rmDrop {p : ℕ} (v : RMVec (p+1)) (i : Fin (p+1)) :
    RMVec (p+1) →ₗ[ZMod 2] RMVec p :=
  LinearMap.pi fun j => LinearMap.proj (i.succAbove j) - v (i.succAbove j) • LinearMap.proj i

lemma rmDrop_ker {p : ℕ} {v : RMVec (p+1)} {i : Fin (p+1)} (hi : v i = 1) (z : RMVec (p+1)) :
    rmDrop v i z = 0 ↔ z = 0 ∨ z = v := by
  constructor
  · intro h
    have hz : ∀ j, z j = v j * z i := by
      intro j
      by_cases he : j = i
      · rw [he,hi,one_mul]
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq he
      exact sub_eq_zero.mp (congrFun h t)
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (z i) with e|e
    · left; funext j; rw [hz j,e,mul_zero]; rfl
    · right; funext j; rw [hz j,e,mul_one]
  · rintro (rfl|rfl)
    · exact map_zero _
    · funext j
      change z (i.succAbove j) - z (i.succAbove j) * z i = 0
      rw [hi,mul_one,sub_self]

theorem rm_empty_slice {p : ℕ} (hm : InRM m n W) (a : RMVec n)
    (L : RMVec n →ₗ[ZMod 2] RMVec (p+1)) (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    {v : RMVec (p+1)} (hv : v ≠ 0) :
    InRM (m+p) n (W.filter (fun x => L (toZMod x - a) = v)) := by
  obtain ⟨i,hi⟩ : ∃ i, v i = 1 := by
    by_contra! h
    exact hv (funext fun i => ((by decide : ∀ c : ZMod 2, c=0 ∨ c=1) (v i)).resolve_right (h i))
  have eq : W.filter (fun x => L (toZMod x - a) = v) =
      W.filter (fun x => ((rmDrop v i).comp L) (toZMod x - a) = 0) := by
    apply Finset.filter_congr
    intro x hx
    rw [LinearMap.comp_apply,rmDrop_ker hi,or_iff_right (he x hx)]
  rw [eq]
  exact rm_cuts hm a _
end

-- AXIOMS
#print axioms anf_linear_moment
#print axioms rm_cut
#print axioms rm_cuts
#print axioms rmDrop_ker
#print axioms rm_empty_slice
end GapsVerification
