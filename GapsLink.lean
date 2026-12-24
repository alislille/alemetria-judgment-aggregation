module

public import Bridge
public import Gaps

@[expose] public section

namespace Miyashita
open Finset
open GapsVerification

def difference {m : ℕ} (p q : World m → ℕ) (w : World m) : ℤ :=
  (p w : ℤ) - (q w : ℤ)

theorem marginals_isTrade {m t : ℕ} (p q : World m → ℕ)
    (h : sameMarginals t p q) : IsTrade (t+1) (difference p q) := by
  intro S a hs
  have he := h S (by omega) a
  change count p (cylinder S a) = count q (cylinder S a) at he
  change (∑ x ∈ cylinder S a, difference p q x) = 0
  unfold difference
  rw [Finset.sum_sub_distrib]
  have castcount (c : World m → ℕ) : (count c (cylinder S a) : ℤ) = ∑ x ∈ cylinder S a, (c x : ℤ) :=
    map_sum (Nat.castAddMonoidHom ℤ) c (cylinder S a)
  rw [← castcount p, ← castcount q, he, sub_self]

theorem disjoint_twiceVolume {m V : ℕ} (p q : World m → ℕ)
    (hp : total p = V) (hq : total q = V) (hd : disjointProfiles p q) :
    twiceVolume (difference p q) = 2 * (V : ℤ) := by
  unfold twiceVolume difference
  have h : (∑ w : World m, |(p w : ℤ) - (q w : ℤ)|) =
      ∑ w : World m, ((p w : ℤ) + (q w : ℤ)) := by
    apply Finset.sum_congr rfl
    intro w hw
    rcases hd w with h0 | h0 <;> simp [h0]
  rw [h,Finset.sum_add_distrib]
  have casttotal (c : World m → ℕ) : (total c : ℤ) = ∑ x, (c x : ℤ) :=
    map_sum (Nat.castAddMonoidHom ℤ) c univ
  rw [← casttotal p, ← casttotal q]
  change (total p : ℤ) + (total q : ℤ) = 2 * (V : ℤ)
  rw [hp,hq]
  omega

theorem gaps_for_exchange (hGaps : GapsStatement) (m t V : ℕ)
    (hV : 0 < V) (hsmall : V < 2^(t+1)) (h : ExchangeExists m t V) :
    ∃ j ≤ t, V = 2^(t+1) - 2^j := by
  obtain ⟨p,q,hp,hq,hd,hm⟩ := h
  have hvol := disjoint_twiceVolume p q hp hq hd
  have hn : ∃ w, difference p q w ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : twiceVolume (difference p q) = 0 := by
      unfold twiceVolume
      simp [hn]
    omega
  have hs : twiceVolume (difference p q) < 2 * (2 : ℤ)^(t+1) := by
    rw [hvol]
    have hc : (V : ℤ) < (2 : ℤ)^(t+1) := by exact_mod_cast hsmall
    omega
  obtain ⟨j,hj,hjv⟩ := hGaps m (t+1) (difference p q) (by omega)
    (marginals_isTrade p q hm) hn hs
  rw [hvol] at hjv
  have heq : (V : ℤ) + (2 : ℤ)^j = (2 : ℤ)^(t+1) := by omega
  have heqN : V + (2 : ℕ)^j = (2 : ℕ)^(t+1) := by exact_mod_cast heq
  exact ⟨j,by omega,by omega⟩

/-- Direct connection to the exact CP43 GapsStatement, not a bespoke
assumption about the desired social conclusion. -/
theorem gaps_cp43_transfer (hGaps : GapsStatement) (m t V : ℕ)
    (ht : 1 ≤ t) (hV : 0 < V) (hsmall : V < 2^(t+1))
    (hs : StabilityChangeExists m t V) :
    ∃ j ≤ t, V = 2^(t+1) - 2^j :=
  gaps_for_exchange hGaps m t V hV hsmall ((spectrum_equivalence m t V ht hV).mpr hs)

#print axioms marginals_isTrade
#print axioms disjoint_twiceVolume
#print axioms gaps_for_exchange
#print axioms gaps_cp43_transfer
end Miyashita
