module

public import RMFull

@[expose] public section
namespace GapsVerification
section
variable {n k p l d : ℕ} {W A B : Finset (Cube n)}

lemma rm_bit {q : ℕ} {v : RMVec q} (hv : v ≠ 0) : ∃ i, v i = 1 := by
  by_contra! h
  exact hv (funext fun i => ((by decide : ∀ c : ZMod 2, c=0 ∨ c=1) (v i)).resolve_right (h i))

lemma rm_three_code (hp : 0 < p) (hpk : p ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    {a : RMVec n} {L : RMVec n →ₗ[ZMod 2] RMVec (p+1)}
    (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0) {b c : RMVec (p+1)}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    InRM (n-(k-p+1)) n (rmSlice W a L b ∪ rmSlice W a L c ∪ rmSlice W a L (b+c)) := by
  cases p with
  | zero => omega
  | succ q =>
    obtain ⟨i,hi⟩ := rm_bit hb
    let D := rmDrop b i
    have hz : D c ≠ 0 := fun h => ((rmDrop_ker hi c).mp h).elim hc hbc.symm
    obtain ⟨t,ht⟩ := rm_bit hz
    let E := rmDrop (D c) t
    have hker (z : RMVec (q+1+1)) : E (D z) = 0 ↔ z = 0 ∨ z = b ∨ z = c ∨ z = b+c := by
      have e : D z = D c ↔ z = c ∨ z = b+c := by
        rw [← sub_eq_zero,← map_sub,rmDrop_ker hi,sub_eq_zero,sub_eq_iff_eq_add]
      rw [rmDrop_ker ht,e,rmDrop_ker hi,or_assoc]
    have eq : rmSlice W a L b ∪ rmSlice W a L c ∪ rmSlice W a L (b+c) =
        W.filter (fun x => (E.comp (D.comp L)) (toZMod x - a) = 0) := by
      ext x
      by_cases hx : x ∈ W
      · simp only [rmSlice,Finset.mem_union,Finset.mem_filter,LinearMap.comp_apply,hker,hx,
          he x hx, false_or, true_and, or_assoc]
      · simp [rmSlice,hx]
    rw [eq,show n-(k-(q+1)+1) = n-k+q by omega]
    exact rm_cuts hm a _

lemma rm_plane_dir (ha : IsAffinePlane n l A) :
    Module.finrank (ZMod 2) (rmPeriods A) = l ∧
    ∀ x ∈ A, ∀ z, z ∈ A ↔ toZMod z - toZMod x ∈ rmPeriods A := by
  obtain ⟨o,U,hr,hU⟩ := ha
  have eq : rmPeriods A = U := by
    ext v
    rw [← rm_tz v,← rmPeriods_iff,affine_plane_period_iff hU]
  rw [eq]
  refine ⟨hr,?_⟩
  intro x hx z
  have h := (hU x).mp hx
  rw [hU]
  constructor
  · intro hz
    simpa only [sub_sub_sub_cancel_right] using U.sub_mem hz h
  · intro hz
    rw [← sub_add_sub_cancel (toZMod z) (toZMod x) (toZMod o)]
    exact U.add_mem hz h

lemma rm_plane_cross (ha : IsAffinePlane n l A) (hb : IsAffinePlane n l B)
    {x y : Cube n} (hx : x ∈ A) (hy : y ∈ B) :
    (A ∩ rmShift (flip x y) B).card =
      2 ^ Module.finrank (ZMod 2) (rmPeriods A ⊓ rmPeriods B : Submodule (ZMod 2) (RMVec n)) := by
  apply affine_plane_card
  refine ⟨x,rmPeriods A ⊓ rmPeriods B,rfl,?_⟩
  intro z
  have eq : toZMod (flip (flip x y) z) - toZMod y = toZMod z - toZMod x := by
    rw [toZMod_flip, toZMod_flip,zmod2_sub_eq_add (toZMod z) (toZMod x)]
    abel
  rw [Finset.mem_inter,rmShift_mem,(rm_plane_dir ha).2 x hx,(rm_plane_dir hb).2 y hy,eq]
  rfl

lemma rm_add_ne_zero {q : ℕ} {b c : RMVec q} (h : b ≠ c) : b+c ≠ 0 := by
  rwa [← zmod2_sub_eq_add,Ne,sub_eq_zero]

lemma rm_double_pow {r s i : ℕ} (h : 2^r + 2^s = (2:ℕ)^i) : r = s := by
  have aux (a b : ℕ) (ha : 2^a + 2^b = (2:ℕ)^i) : b ≤ a := by
    by_contra! hlt
    have e : (2:ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) hlt
    have p' : 0 < (2:ℕ)^a := by positivity
    have hi : b < i := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have hh : (2:ℕ)^(b+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
    rw [pow_succ] at hh
    omega
  exact le_antisymm (aux s r (by rwa [add_comm])) (aux r s h)

end

-- AXIOMS
#print axioms rm_bit
#print axioms rm_three_code
#print axioms rm_plane_dir
#print axioms rm_plane_cross
#print axioms rm_add_ne_zero
#print axioms rm_double_pow
end GapsVerification
