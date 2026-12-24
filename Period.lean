module

public import Gaps
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace GapsVerification
variable {n k : ℕ}

def flip (u x : Cube n) : Cube n := fun i => Bool.xor (x i) (u i)
theorem flip_flip (u x : Cube n) : flip u (flip u x) = x := by
  funext i
  unfold flip
  cases x i <;> cases u i <;> rfl

theorem trade_translate {g : Cube n → ℤ} (hg : IsTrade k g) (u : Cube n) :
    IsTrade k (fun x => g (flip u x)) := by
  intro S a hs
  refine Eq.trans ?_ (hg S (flip u a) hs)
  apply Finset.sum_nbij' (flip u) (flip u)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    exact congrArg (fun b => Bool.xor b (u i)) ((Finset.mem_filter.mp hx).2 i hi)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    have hx' := (Finset.mem_filter.mp hx).2 i hi
    exact (congrArg (fun b => Bool.xor b (u i)) hx').trans (congrFun (flip_flip u a) i)
  · exact fun x _ => flip_flip u x
  · exact fun x _ => flip_flip u x
  · exact fun _ _ => rfl

def plus (u : Cube n) (g : Cube n → ℤ) (x : Cube n) := (g x + g (flip u x))/2
def minus (u : Cube n) (g : Cube n → ℤ) (x : Cube n) := (g x - g (flip u x))/2
def OddPeriod (u : Cube n) (g : Cube n → ℤ) := ∀ x, g x % 2 = g (flip u x) % 2

theorem split_is_trade {g : Cube n → ℤ} (hg : IsTrade k g) {u : Cube n}
    (hp : OddPeriod u g) : IsTrade k (plus u g) ∧ IsTrade k (minus u g) := by
  have ht := trade_translate hg u
  have h₁ : ∀ x, plus u g x + minus u g x = g x :=
    fun x => (split_reconstruction _ _ (hp x)).1
  have h₂ : ∀ x, plus u g x - minus u g x = g (flip u x) :=
    fun x => (split_reconstruction _ _ (hp x)).2
  constructor <;> intro S a hs
  all_goals
    have h := hg S a hs
    have h' := ht S a hs
    simp only [← h₁, Finset.sum_add_distrib] at h
    simp only [← h₂, Finset.sum_sub_distrib] at h'
    omega

theorem sum_flip (u : Cube n) (f : Cube n → ℤ) :
    (∑ x, f (flip u x)) = ∑ x, f x := by
  exact Fintype.sum_equiv (⟨flip u, flip u, flip_flip u, flip_flip u⟩ : Cube n ≃ Cube n)
    _ _ (fun _ => rfl)

theorem abs_eq_ab (p : ℤ) : |p| = ab p := by
  unfold ab
  split
  · exact abs_of_nonneg (by omega)
  · exact abs_of_nonpos (by omega)

theorem doubleInt (x : ℤ) : 2 * x = x + x := by omega

theorem volume_contraction {g : Cube n → ℤ} {u : Cube n} (hp : OddPeriod u g) :
    twiceVolume (plus u g) ≤ twiceVolume g ∧ twiceVolume (minus u g) ≤ twiceVolume g := by
  have bound (f : Cube n → ℤ) (h : ∀ x, 2 * ab (f x) ≤ ab (g x) + ab (g (flip u x))) :
      twiceVolume f ≤ twiceVolume g := by
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
    simp only [doubleInt, Finset.sum_add_distrib] at h'
    have h'' := sum_flip u (fun x => ab (g x))
    unfold twiceVolume
    simp only [abs_eq_ab]
    omega
  exact ⟨bound _ (fun x => (split_contraction _ _ (hp x)).1),
    bound _ (fun x => (split_contraction _ _ (hp x)).2)⟩

theorem point_norm (p q : ℤ) (h : p % 2 = q % 2) :
    ab ((p+q)/2) + ab ((p-q)/2) = ab p + 2 * excess q - 2 * min (excess p) (excess q) := by
  unfold excess ab
  split_ifs <;> omega

theorem split_exact_norm {g : Cube n → ℤ} {u : Cube n} (hp : OddPeriod u g) :
    twiceVolume (plus u g) + twiceVolume (minus u g) =
    twiceVolume g + 2 * (∑ x, excess (g x)) -
    2 * ∑ x, min (excess (g x)) (excess (g (flip u x))) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun x _ => point_norm (g x) (g (flip u x)) (hp x))
  have hh := sum_flip u (fun x => excess (g x))
  simp only [Finset.sum_sub_distrib, doubleInt, Finset.sum_add_distrib] at h
  simp only [twiceVolume, plus, minus, abs_eq_ab, doubleInt]
  omega

#print axioms doubleInt
#print axioms flip_flip
#print axioms trade_translate
#print axioms split_is_trade
#print axioms sum_flip
#print axioms abs_eq_ab
#print axioms volume_contraction
#print axioms point_norm
#print axioms split_exact_norm
end GapsVerification
