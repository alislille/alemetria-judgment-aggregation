module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
namespace GapsStructure
variable {G : Type*} [AddCommGroup G]

def IsPeriod (W : G → Prop) (u : G) : Prop := ∀ x, W x ↔ W (x + u)

theorem period_zero (W : G → Prop) : IsPeriod W 0 := by
  intro x
  simp

theorem period_add (W : G → Prop) {u v : G}
    (hu : IsPeriod W u) (hv : IsPeriod W v) : IsPeriod W (u + v) := by
  intro x
  simpa [add_assoc] using (hu x).trans (hv (x + u))

theorem two_proper_subgroups (H K : AddSubgroup G)
    (a b : G) (ha : a ∉ H) (hb : b ∉ K) :
    ∃ u, u ∉ H ∧ u ∉ K := by
  by_cases hak : a ∈ K
  · by_cases hbh : b ∈ H
    · refine ⟨a + b, ?_, ?_⟩
      · intro h
        have := H.sub_mem h hbh
        apply ha
        simpa using this
      · intro h
        have := K.sub_mem h hak
        apply hb
        simpa [add_comm a b] using this
    · exact ⟨b, hbh, hb⟩
  · exact ⟨a, ha, hak⟩

-- Direct stabilizer inclusion for a symmetric difference of subgroups.
def SymDiff (U V : AddSubgroup G) (x : G) : Prop :=
  (x ∈ U ∧ x ∉ V) ∨ (x ∈ V ∧ x ∉ U)

theorem mem_add_iff_mem (U : AddSubgroup G) {u : G} (hu : u ∈ U) (x : G) :
    x + u ∈ U ↔ x ∈ U := by
  constructor
  · intro h
    simpa using U.sub_mem h hu
  · intro h
    exact U.add_mem h hu

theorem common_direction_period (U V : AddSubgroup G) {u : G}
    (hu : u ∈ U) (hv : u ∈ V) : IsPeriod (SymDiff U V) u := by
  intro x
  unfold SymDiff
  rw [mem_add_iff_mem U hu x, mem_add_iff_mem V hv x]

-- A direct proof of the converse using two witnesses in U outside V.
theorem no_extra_period (U V : AddSubgroup G) (u x y : G)
    (hx : x ∈ U) (hy : y ∈ U)
    (hxv : x ∉ V) (hyv : y ∉ V) (hxy : x + y ∉ V)
    (htwo : ∀ a : G, a + a = 0)
    (hp : IsPeriod (SymDiff U V) u) : u ∈ U ∧ u ∈ V := by
  have h0 : ¬ SymDiff U V 0 := by
    simp [SymDiff]
  have hn : ¬ SymDiff U V u := by
    intro h
    apply h0
    apply (hp 0).mpr
    simpa using h
  by_cases hu : u ∈ U
  · refine ⟨hu, ?_⟩
    by_contra hv
    exact hn (Or.inl ⟨hu, hv⟩)
  · have hv : u ∉ V := by
      intro h
      exact hn (Or.inr ⟨h, hu⟩)
    have hxw : SymDiff U V x := Or.inl ⟨hx, hxv⟩
    have hyw : SymDiff U V y := Or.inl ⟨hy, hyv⟩
    have hxu : x + u ∉ U := by
      intro h
      apply hu
      have hh := U.sub_mem h hx
      simpa [add_comm x u] using hh
    have hyu : y + u ∉ U := by
      intro h
      apply hu
      have hh := U.sub_mem h hy
      simpa [add_comm y u] using hh
    have hxuv : x + u ∈ V := by
      rcases (hp x).mp hxw with h | h
      · exact False.elim (hxu h.1)
      · exact h.1
    have hyuv : y + u ∈ V := by
      rcases (hp y).mp hyw with h | h
      · exact False.elim (hyu h.1)
      · exact h.1
    have hsum := V.add_mem hxuv hyuv
    have heq : (x + u) + (y + u) = x + y := by
      calc
        (x + u) + (y + u) = (x + y) + (u + u) := by abel
        _ = x + y := by rw [htwo u, add_zero]
    rw [heq] at hsum
    exact False.elim (hxy hsum)

#print axioms period_zero
#print axioms period_add
#print axioms two_proper_subgroups
#print axioms common_direction_period
#print axioms mem_add_iff_mem
#print axioms no_extra_period
end GapsStructure
