module

public import Bridge
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Miyashita
open Finset
def w000 : World 3 := fun _ => false
def w011 : World 3 := fun i => if i = 0 then false else if i = 1 then true else true
def w101 : World 3 := fun i => if i = 0 then true else if i = 1 then false else true
def w110 : World 3 := fun i => if i = 0 then true else if i = 1 then true else false
def pExample (w : World 3) : ℕ :=
  if w = w000 then 4 else if w = w011 ∨ w = w101 ∨ w = w110 then 1 else 0
def w001 : World 3 := fun i => if i = 0 then false else if i = 1 then false else true
def w010 : World 3 := fun i => if i = 0 then false else if i = 1 then true else false
def w100 : World 3 := fun i => if i = 0 then true else if i = 1 then false else false
def w111 : World 3 := fun i => if i = 0 then true else if i = 1 then true else true
def qExample (w : World 3) : ℕ :=
  if w = w000 then 3 else if w = w001 ∨ w = w010 ∨ w = w100 ∨ w = w111 then 1 else 0
def fExample : Finset (World 3) :=
  univ.filter (fun w => (w 0 && w 1) || (!w 1 && w 2))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem example_total_P : total pExample = 7 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem example_total_Q : total qExample = 7 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem example_remainder : remainder pExample qExample = 4 := by decide
theorem example_dominant : dominant pExample w000 := by
  unfold dominant
  rw [example_total_P]
  decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem example_nondominant : ∀ w, ¬ dominant qExample w := by
  unfold dominant
  rw [example_total_Q]
  decide
theorem example_F_nonempty : fExample.Nonempty := by
  refine ⟨w111,?_⟩
  decide
theorem example_F_compl_nonempty : fExampleᶜ.Nonempty := by
  refine ⟨w000,?_⟩
  decide

#print axioms example_total_P
#print axioms example_nondominant
end Miyashita
namespace Miyashita
open Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem example_marginals : sameMarginals 2 pExample qExample := by
  unfold sameMarginals
  decide

theorem example_ranges :
    majorityRange pExample fExample = {false} ∧
    majorityRange qExample fExample = Set.univ := by
  constructor
  · have h := dominant_range pExample w000 example_dominant fExample
    have hc : decide (w000 ∈ fExample) = false := by decide
    rwa [hc] at h
  · exact nondominant_range qExample 4 (by decide) (by exact example_total_Q)
      example_nondominant fExample example_F_nonempty example_F_compl_nonempty

theorem example_direct_votes :
    majority pExample fExample = false ∧ majority qExample fExample = false := by decide

#print axioms example_marginals
#print axioms example_ranges
#print axioms example_direct_votes
end Miyashita
