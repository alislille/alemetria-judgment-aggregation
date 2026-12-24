module

public import Period

@[expose] public section

namespace GapsVerification

theorem square_residue (x : ℤ) : (x*x)%2 = x%2 := by
  rw [Int.mul_emod]
  have h : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases h with ha | ha <;> rw [ha] <;> decide

theorem sum_square_residue {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i * f i)%2 = (∑ i ∈ s, f i)%2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod,
        square_residue, ih, ← Int.add_emod]

variable {n k : ℕ}
def slice (g : Cube n → ℤ) (i : Fin n) (b : Bool) (x : Cube n) :=
  if x i = b then g x else 0

theorem trade_slice {g : Cube n → ℤ} (hg : IsTrade (k+1) g)
    (i : Fin n) (b : Bool) : IsTrade k (slice g i b) := by
  intro S a hs
  by_cases hi : i ∈ S
  · by_cases hb : a i = b
    · refine Eq.trans ?_ (hg S a (by omega))
      apply Finset.sum_congr rfl
      intro x hx
      have he := (Finset.mem_filter.mp hx).2 i hi
      simp [slice, he, hb]
    · apply Finset.sum_eq_zero
      intro x hx
      have he := (Finset.mem_filter.mp hx).2 i hi
      simp [slice, he, hb]
  · let a' : Cube n := fun j => if j = i then b else a j
    have hcard : (insert i S).card < k + 1 := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    refine Eq.trans ?_ (hg (insert i S) a' hcard)
    unfold slice
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, he'⟩ j hj
      rcases Finset.mem_insert.mp hj with hji | hjs
      · subst j
        simp [a', he']
      have hn : j ≠ i := fun eq => hi (eq ▸ hjs)
      simpa [a', hn] using he j hjs
    · intro he
      constructor
      · intro j hjs
        have hn : j ≠ i := fun eq => hi (eq ▸ hjs)
        simpa [a', hn] using he j (Finset.mem_insert_of_mem hjs)
      · simpa [a'] using he i (Finset.mem_insert_self i S)

theorem trade_two_points {g : Cube n → ℤ} (hg : IsTrade (k+1) g)
    {x : Cube n} (hx : g x ≠ 0) : ∃ y, g y ≠ 0 ∧ ∃ i, x i ≠ y i := by
  classical
  have hz : ∑ z, g z = 0 := by simpa using hg ∅ x (by simp)
  by_contra h
  apply hx
  refine Eq.trans ?_ hz
  symm
  apply Finset.sum_eq_single x
  · intro y _ hy
    by_contra hn
    apply hy
    symm
    funext i
    by_contra he
    exact h ⟨y, hn, i, he⟩
  · simp

theorem mass_slices (g : Cube n → ℤ) (i : Fin n) (b c : Bool) (h : b ≠ c) :
    twiceVolume g = twiceVolume (slice g i b) + twiceVolume (slice g i c) := by
  unfold twiceVolume
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases b <;> cases c <;> cases h' : x i <;> simp_all [slice]

-- An independent induction on strength. No low-weight classification is assumed.
theorem trade_minimum {g : Cube n → ℤ} (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0) :
    (2:ℤ)^k ≤ twiceVolume g := by
  induction k generalizing g with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun y => |g y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have hp : 0 < |g x| := abs_pos.mpr hx
    unfold twiceVolume
    rw [pow_zero]
    omega
  | succ k ih =>
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,i,hxy⟩ := trade_two_points hg hx
    have left := ih (trade_slice hg i (x i)) ⟨x, by simpa [slice] using hx⟩
    have right := ih (trade_slice hg i (y i)) ⟨y, by simpa [slice] using hy⟩
    rw [mass_slices g i _ _ hxy, pow_succ]
    omega

theorem odd_support_nonempty {g : Cube n → ℤ} (hg : IsTrade k g)
    (hn : ∃ x, g x ≠ 0) (hs : twiceVolume g < 2 * (2 : ℤ)^k) :
    ∃ x, g x % 2 ≠ 0 := by
  by_contra h
  have he : ∀ x, g x % 2 = 0 := fun x => by
    by_contra hc
    exact h ⟨x,hc⟩
  let f : Cube n → ℤ := fun x => g x / 2
  have hd : ∀ x, g x = f x + f x := by
    intro x
    dsimp [f]
    have hx := he x
    omega
  have hf : IsTrade k f := by
    intro S a hsa
    have h' := hg S a hsa
    simp only [hd, Finset.sum_add_distrib] at h'
    omega
  obtain ⟨x, hx⟩ := hn
  have hfx : f x ≠ 0 := by
    have hh := hd x
    omega
  have hlow := trade_minimum hf ⟨x,hfx⟩
  have eq : twiceVolume g = twiceVolume f + twiceVolume f := by
    unfold twiceVolume
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [hd, abs_eq_ab, abs_eq_ab]
    unfold ab
    split_ifs <;> omega
  omega

#print axioms odd_support_nonempty

#print axioms square_residue
#print axioms sum_square_residue
#print axioms trade_slice
#print axioms trade_two_points
#print axioms mass_slices
#print axioms trade_minimum
end GapsVerification
