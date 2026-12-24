module

public import KasamiTokuraBase

@[expose] public section

namespace GapsVerification

def ktBit {n : ℕ} (i : Fin n) : Cube n := fun j => decide (j = i)

lemma anf_flip_coeff {n : ℕ} {F : Cube n → ZMod 2} {d : ℕ} (hf : anfDegLe d F)
    (I : Finset (Fin n)) (hi : d ≤ I.card) (i : Fin n) :
    anfCoeff (fun x => F (flip (ktBit i) x)) I = anfCoeff F I := by
  classical
  let u := ktBit i
  let face := fun (J : Finset (Fin n)) =>
    Finset.univ.filter (fun x : Cube n => ∀ j, j ∉ J → x j = false)
  change (∑ x ∈ face I, F (flip u x)) = ∑ x ∈ face I, F x
  have hpres (J : Finset (Fin n)) (hij : i ∈ J) (x : Cube n) (hx : x ∈ face J) :
      flip u x ∈ face J := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj => ?_⟩
    have hne : j ≠ i := fun e => hj (e.symm ▸ hij)
    simp [flip,u,ktBit,hne,(Finset.mem_filter.mp hx).2 j hj]
  by_cases e : i ∈ I
  · exact Finset.sum_nbij' (flip u) (flip u) (fun x => hpres I e x) (fun x => hpres I e x)
      (fun x _ => flip_flip u x) (fun x _ => flip_flip u x) (fun _ _ => rfl)
  let S := face (insert i I)
  have ht (x : Cube n) : x ∈ face I ↔ x ∈ S ∧ x i = false := by
    simp only [face,S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,not_or]
    constructor
    · intro h
      exact ⟨fun j hj => h j hj.2, h i e⟩
    · rintro ⟨h,hx⟩ j hj
      by_cases he : j = i
      · exact he.symm ▸ hx
      · exact h j ⟨he,hj⟩
  have heq : (∑ x ∈ face I, F (flip u x)) = ∑ x ∈ S.filter (fun x => ¬ x i = false), F x := by
    apply Finset.sum_nbij' (flip u) (flip u)
    · intro x hx
      obtain ⟨hs,he⟩ := (ht x).mp hx
      exact Finset.mem_filter.mpr ⟨hpres _ (Finset.mem_insert_self _ _) x hs,
        by simp [flip,u,ktBit,he]⟩
    · intro x hx
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
      exact (ht _).mpr ⟨hpres _ (Finset.mem_insert_self _ _) x hs,
        by simp [flip,u,ktBit,show x i = true by simpa using he]⟩
    · exact fun x _ => flip_flip u x
    · exact fun x _ => flip_flip u x
    · exact fun _ _ => rfl
  have hs : (∑ x ∈ S, F x) = 0 := hf _ (by rw [Finset.card_insert_of_notMem e]; omega)
  have hzero := Finset.sum_filter_add_sum_filter_not S (fun x => x i = false) F
  rw [hs] at hzero
  have hi' : face I = S.filter (fun x => x i = false) := by
    ext x
    conv_rhs => rw [Finset.mem_filter]
    exact ht x
  rw [heq,hi']
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ hzero

theorem anf_translate_top {n d : ℕ} {F : Cube n → ZMod 2} (hf : anfDegLe d F)
    (u : Cube n) (I : Finset (Fin n)) (hi : d ≤ I.card) :
    anfCoeff (fun x => F (flip u x)) I = anfCoeff F I := by
  classical
  let bits := fun (s : Finset (Fin n)) (i : Fin n) => decide (i ∈ s)
  suffices ∀ s, ∀ J : Finset (Fin n), d ≤ J.card →
      anfCoeff (fun x => F (flip (bits s) x)) J = anfCoeff F J by
    have hu : bits (Finset.univ.filter fun i => u i = true) = u := by
      funext i; simp [bits]
    rw [← hu]; exact this _ _ hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro J _
    have hz (x : Cube n) : flip (bits ∅) x = x := by funext j; simp [bits,flip]
    simp only [hz]
  | @insert i s his ih =>
    intro J hj
    let G := fun x => F (flip (bits s) x)
    have hg : anfDegLe d G := fun K hK => (ih K hK.le).trans (hf K hK)
    have he : (fun x => F (flip (bits (insert i s)) x)) = fun x => G (flip (ktBit i) x) := by
      funext x
      apply congrArg F
      funext j
      by_cases h : j = i
      · subst j; simp [bits,ktBit,flip,his]
      · simp [bits,ktBit,flip,h]
    rw [he]
    exact (anf_flip_coeff hg J hj i).trans (ih J hj)

theorem anf_derivative {n d : ℕ} {F : Cube n → ZMod 2} (hf : anfDegLe d F)
    (u : Cube n) (I : Finset (Fin n)) (hi : d ≤ I.card) :
    anfCoeff (fun x => F (flip u x) - F x) I = 0 := by
  have h := anf_translate_top hf u I hi
  unfold anfCoeff at *
  rw [Finset.sum_sub_distrib, h, sub_self]

section
variable {n k : ℕ} {W : Finset (Cube n)}

theorem rm_weight_lower_bound (hk : k ≤ n) (hw : W.Nonempty) (hm : InRM (n-k) n W) :
    2^k ≤ W.card := by
  obtain ⟨x,hx⟩ := hw
  have h := anf_weight_lower_bound ((inRM_iff_anfDegLe _ _ _).mp hm)
    ⟨x,by simp [hx]⟩ (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at h
  simpa using h

def rmShift (u : Cube n) (W : Finset (Cube n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x => flip u x ∈ W)

lemma rmShift_card (u : Cube n) (W : Finset (Cube n)) : (rmShift u W).card = W.card := by
  refine Finset.card_bij (fun x _ => flip u x) (fun x hx => (Finset.mem_filter.mp hx).2) ?_ ?_
  · intro a _ b _ e
    simpa [flip_flip] using congrArg (flip u) e
  · exact fun x hx => ⟨flip u x, by simp [rmShift,flip_flip,hx],flip_flip u x⟩

theorem rm_derivative_bound (hk : k ≤ n) (hm : InRM (n-k) n W) (u : Cube n) :
    (∀ x, x ∈ W ↔ flip u x ∈ W) ∨ 2^(k+1) ≤ (symmDiff W (rmShift u W)).card := by
  let F := fun x => if x ∈ W then (1:ZMod 2) else 0
  let D := fun x => F (flip u x) - F x
  have hf : anfDegLe (n-k) F := (inRM_iff_anfDegLe _ _ _).mp hm
  by_cases h : ∀ x, x ∈ W ↔ flip u x ∈ W
  · exact Or.inl h
  right
  have hd : ∃ x, D x ≠ 0 := by
    by_contra! he
    apply h
    intro x
    have t := sub_eq_zero.mp (he x)
    by_cases a : x ∈ W <;> by_cases b : flip u x ∈ W <;> simp_all only [F,a,b,if_true,if_false,
      one_ne_zero,zero_ne_one,iff_self, not_false_eq_true, not_true_eq_false, false_iff, true_iff]
  have hp : k < n := by
    by_contra he
    obtain ⟨x,hx⟩ := hd
    apply hx
    rw [anf_expansion D x]
    apply Finset.sum_eq_zero
    intro I _
    exact mul_eq_zero_of_left (anf_derivative hf u I (by omega)) _
  have hh : anfDegLe (n-(k+1)) D := fun I hI => anf_derivative hf u I (by omega)
  have he : Finset.univ.filter (fun x => D x ≠ 0) = symmDiff W (rmShift u W) := by
    ext x
    rw [Finset.mem_symmDiff]
    by_cases a : x ∈ W <;> by_cases b : flip u x ∈ W <;> simp [D,F,rmShift,a,b]
  have hle := anf_weight_lower_bound hh hd (Nat.sub_le _ _)
  rwa [Nat.sub_sub_self hp,he] at hle

theorem rm_overlap_period (hk : k ≤ n) (hm : InRM (n-k) n W) (u : Cube n)
    (h : W.card < 2^k + (W ∩ rmShift u W).card) : ∀ x, x ∈ W ↔ flip u x ∈ W := by
  rcases rm_derivative_bound hk hm u with ht|ht
  · exact ht
  have e := symmDiff_card_eq W (rmShift u W)
  rw [rmShift_card] at e
  rw [pow_succ] at ht
  omega

theorem rm_minimum_plane (hk : k ≤ n) (hw : W.Nonempty) (hm : InRM (n-k) n W)
    (hc : W.card = 2^k) : IsAffinePlane n k W := by
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {v | ∀ x : Cube n, x ∈ W ↔ flip (ofZMod v) x ∈ W}
      zero_mem' := by
        have hz (x : Cube n) : flip (ofZMod 0) x = x := by funext i; simp [flip,ofZMod,zmodToBool]
        exact fun x => by rw [hz]
      add_mem' := by
        intro a b ha hb x
        have he : flip (ofZMod (a+b)) x = flip (ofZMod b) (flip (ofZMod a) x) := by
          apply toZMod_inj
          have hf (v : Fin n → ZMod 2) : toZMod (ofZMod v) = v := (cubeZModEquiv n).right_inv v
          rw [toZMod_flip,toZMod_flip,toZMod_flip,hf,hf,hf,add_assoc]
        rw [he]
        exact (ha x).trans (hb _)
      smul_mem' := by
        intro a v hv
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl|rfl
        · rw [zero_smul]
          intro x
          have e : flip (ofZMod 0) x = x := by funext i; simp [flip,ofZMod,zmodToBool]
          rw [e]
        · rwa [one_smul] }
  obtain ⟨a,ha⟩ := hw
  have hmem (x : Cube n) : x ∈ W ↔ toZMod x - toZMod a ∈ U := by
    let u := ofZMod (toZMod x - toZMod a)
    have he : flip u a = x := by
      apply toZMod_inj
      have hf : toZMod u = toZMod x - toZMod a := (cubeZModEquiv n).right_inv _
      rw [toZMod_flip,hf,add_sub_cancel]
    constructor
    · intro hx
      apply rm_overlap_period hk hm u
      have hne : (W ∩ rmShift u W).Nonempty := ⟨a,by simp [rmShift,ha,he,hx]⟩
      have := Finset.card_pos.mpr hne
      omega
    · intro hx
      exact he ▸ (hx a).mp ha
  have hp : IsAffinePlane n (Module.finrank (ZMod 2) U) W := ⟨a,U,rfl,hmem⟩
  have eq := (affine_plane_card hp).symm.trans hc
  have e := (Nat.pow_right_injective (by decide : 2 ≤ 2)) eq
  rwa [e] at hp
end

-- AXIOMS
#print axioms anf_flip_coeff
#print axioms anf_translate_top
#print axioms anf_derivative
#print axioms rm_weight_lower_bound
#print axioms rmShift_card
#print axioms rm_derivative_bound
#print axioms rm_overlap_period
#print axioms rm_minimum_plane
end GapsVerification
