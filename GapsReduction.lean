module

public import GapsBinary
public import RMFlat
public import KTBridge

@[expose] public section

namespace GapsVerification

def RMThinGeometry : Prop :=
  ∀ (n k j : ℕ) (W : Finset (Cube n)),
    2 ≤ j → j+2 ≤ k → k ≤ n → InRM (n-k) n W →
    W.card + 2^(j+1) = 2^(k+1) →
    Module.finrank (ZMod 2) (rmPeriods W) + 1 < j →
    ∃ P, IsAffinePlane n (k+2) P ∧ W ⊆ P

lemma rm_thin_of_kt (h : KasamiTokuraStatement) : RMThinGeometry := by
  intro n k j W hj hjk hkn hm hw hd
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 0 < (2:ℕ)^(j+1) := by positivity
  have hgt : 2^k < W.card := by rw [pow_succ _ k] at hw; omega
  have hn := Finset.card_pos.mp (Nat.zero_lt_of_lt hgt)
  rcases h n k W (by omega) hkn hm hn (by omega) with
    hmin|⟨A,B,d,h2,hdk,_,ha,hb,hne,hc,e⟩|⟨_,_,_,P,_,_,_,hp,hs,_⟩
  · rw [affine_plane_card hmin] at hgt; omega
  · have hsz := symmDiff_card_eq A B
    rw [←e,affine_plane_card ha,affine_plane_card hb,hc] at hsz
    rw [pow_succ _ k,pow_succ _ j] at hw
    have he := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2^j = 2^(k-d) by omega)
    obtain ⟨H,hr,hper⟩ := typeA_period_group ha hb hne hc h2 hdk
    rw [← e] at hper
    have hle : H ≤ rmPeriods W := by
      intro v hv
      have h' := (rmPeriods_iff W (ofZMod v)).mp ((hper _).mpr (by rwa [rm_tz]))
      rwa [rm_tz] at h'
    have hge : j ≤ Module.finrank (ZMod 2) (rmPeriods W) :=
      (he.trans hr.symm).le.trans (Submodule.finrank_mono hle)
    omega
  · exact ⟨P,hp,hs⟩

lemma rm_thin_of_normal_form (h : KTNormalFormStatement) : RMThinGeometry :=
  rm_thin_of_kt (kt_normalForm_implies_interface h)

theorem gaps_flat_nonminimal {n k j : ℕ} {g : Cube n → ℤ}
    (hj : j+2 ≤ k) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0)
    (hlt : twiceVolume g < 2 * (2:ℤ)^k)
    (hw : ((oddSupport g).card : ℤ) = 2 * ((2:ℤ)^k - 2^j))
    {P : Finset (Cube n)} (hp : IsAffinePlane n (k+2) P) (hs : oddSupport g ⊆ P) :
    ∃ i < k, twiceVolume g = 2 * ((2:ℤ)^k - 2^i) := by
  let H := rmPeriods (oddSupport g)
  by_cases hd : j-1 ≤ Module.finrank (ZMod 2) H
  · exact gaps_large_period hj hg hlt hw H hd (fun u => (rmPeriods_iff _ u).mpr)
  obtain ⟨I,hI,hinj⟩ := affine_plane_exists_inj_proj hp
  have hkn : k+2 ≤ n := by
    have h := Finset.card_le_univ I
    rw [hI,Fintype.card_fin] at h
    exact h
  have hwc : (oddSupport g).card + 2^(j+1) = 2^(k+1) := by
    have eq : ((oddSupport g).card : ℤ) + 2^(j+1) = (2:ℤ)^(k+1) := by
      rw [pow_succ,pow_succ]; omega
    exact_mod_cast eq
  obtain ⟨x,hx⟩ := odd_support_nonempty hg hn hlt
  have hr := rm_flat_period_rank hkn (oddSupport_in_RM hg (by omega : k ≤ n))
    ⟨x,mem_oddSupport.mpr hx⟩ hwc hp hs
  change ¬ j-1 ≤ Module.finrank (ZMod 2) (rmPeriods (oddSupport g)) at hd
  have hm : (oddSupport g).card = 2^(k+1) - 2^(k+1-(k-j)) := by
    rw [show k+1-(k-j) = j+1 by omega]; omega
  have hdim : Module.finrank (ZMod 2) (rmPeriods (oddSupport g)) = k+2-2*(k-j) := by omega
  have ht := typeB_spectrum (by omega : 4 ≤ k) hkn hg hlt
    (ν := k-j) (by omega) (by omega) hp hs hm hI hinj
    (H := rmPeriods (oddSupport g)) hdim (rmPeriods_iff _)
  omega

theorem gaps_by_odd_geometry {n k : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0)
    (hlt : twiceVolume g < 2 * (2:ℤ)^k)
    (geom : ∀ j, 2 ≤ j → j+2 ≤ k →
      (oddSupport g).card + 2^(j+1) = 2^(k+1) →
      Module.finrank (ZMod 2) (rmPeriods (oddSupport g)) + 1 < j →
      ∃ P, IsAffinePlane n (k+2) P ∧ oddSupport g ⊆ P) :
    ∃ i < k, twiceVolume g = 2 * ((2:ℤ)^k - 2^i) := by
  have hkn := trade_dim_le hg hn
  obtain ⟨j,hj,hw⟩ := odd_weight_spectrum hk hg hn hlt
  by_cases h : j+2 ≤ k
  · by_cases hd : j-1 ≤ Module.finrank (ZMod 2) (rmPeriods (oddSupport g))
    · exact gaps_large_period h hg hlt hw _ hd (fun u => (rmPeriods_iff _ u).mpr)
    have ht : (oddSupport g).card + 2^(j+1) = 2^(k+1) := by
      have e : ((oddSupport g).card : ℤ) + 2^(j+1) = (2:ℤ)^(k+1) := by
        rw [pow_succ,pow_succ]; omega
      exact_mod_cast e
    obtain ⟨P,hp,hs⟩ := geom j (by omega) h ht (by omega)
    exact gaps_flat_nonminimal h hg hn hlt hw hp hs
  · have he : (2:ℤ)^k = 2^j * 2 := by rw [show k=j+1 by omega,pow_succ]
    have hwc : (oddSupport g).card = 2^k := by
      exact_mod_cast (show ((oddSupport g).card : ℤ) = (2:ℤ)^k by omega)
    obtain ⟨x,hx⟩ := odd_support_nonempty hg hn hlt
    exact minimalW_spectrum hk hkn hg hn hlt
      (rm_minimum_plane hkn ⟨x,mem_oddSupport.mpr hx⟩ (oddSupport_in_RM hg hkn) hwc)

theorem gaps_from_thin_geometry (h : RMThinGeometry) : GapsStatement := by
  intro n k g hk hg hn hlt
  have hkn := trade_dim_le hg hn
  exact gaps_by_odd_geometry hk hg hn hlt
    (fun j hj hjk => h n k j (oddSupport g) hj hjk hkn (oddSupport_in_RM hg hkn))

theorem gaps_flat {n k : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0)
    (hlt : twiceVolume g < 2 * (2:ℤ)^k)
    {P : Finset (Cube n)} (hp : IsAffinePlane n (k+2) P) (hs : oddSupport g ⊆ P) :
    ∃ i < k, twiceVolume g = 2 * ((2:ℤ)^k - 2^i) :=
  gaps_by_odd_geometry hk hg hn hlt (fun _ _ _ _ _ => ⟨P,hp,hs⟩)

-- AXIOMS
#print axioms rm_thin_of_kt
#print axioms rm_thin_of_normal_form
#print axioms gaps_flat_nonminimal
#print axioms gaps_by_odd_geometry
#print axioms gaps_from_thin_geometry
#print axioms gaps_flat
end GapsVerification
