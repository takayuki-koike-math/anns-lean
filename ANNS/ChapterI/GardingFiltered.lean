module

public import ANNS.ChapterI.GardingFrozenIdentity
public import ANNS.ChapterI.EllipticSystemCommutator

/-! # Removing the lower orders in the integrated chart equation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}

variable {K U : Set (Chart n)} {c : Chart n → ℂ} {F : Fin r → ℕ → Chart n → ℂ}

def weightedEnergy (A : Coefficients n r (2*m)) (c : Chart n → ℂ) (f : Fin r → Chart n → ℂ) :=
  ∑ a, ∑ z : FullIndex n r (2*m),weightedTerm (fun y ↦ A z.1 y a z.2) c (canonicalWord z.1.2)
    (fun y ↦ c y * f a y) (f z.2)

def filteredEnergy (A : Coefficients n r (2*m)) (f : Fin r → Chart n → ℂ)
    (a : Fin r) (z : FullIndex n r (2*m)) : ℂ :=
  if z.1.1 = Fin.last (2*m) then
    balancedTerm m (fun y ↦ A z.1 y a z.2) (canonicalWord z.1.2) (f a) (f z.2)
  else 0

theorem filtered_sum (A : Coefficients n r (2*m)) (f : Fin r → Chart n → ℂ) :
    (∑ a,∑ z,filteredEnergy A f a z) = balancedEnergy A f := by
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma,filteredEnergy,entry]
  rw [Finset.sum_eq_single (Fin.last (2*m))]
  · simp only [ite_true]
    rfl
  · intro j _ hj
    simp [hj]
  · simp

theorem filtered_limit (hK : IsCompact K) (hF : ∀ b,LowerFamily K m (F b))
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ K) (a : Fin r) (z : FullIndex n r (2*m)) :
    Tendsto (fun t ↦ weightedTerm (fun y ↦ A z.1 y a z.2) c (canonicalWord z.1.2)
        (fun y ↦ c y * F a t y) (F z.2 t) -
      filteredEnergy A (fun b y ↦ c y * F b t y) a z) atTop (𝓝 0) := by
  have h₁ := (hF a).multiply hK hc
  have hs (t : ℕ) : tsupport (fun y ↦ c y * F a t y) ⊆ K := tsupport_mul_subset_left.trans hcs
  by_cases h : z.1.1 = Fin.last (2*m)
  · simp only [filteredEnergy,ite_eq_left h]
    exact balanced_limit hK h₁ (hF z.2) hs (hA z.1 a z.2) hc _ (by rw [canonicalWord_length,h]; exact le_rfl)
  · simp only [filteredEnergy,ite_eq_right h,sub_zero]
    apply weighted_small hK h₁ (hF z.2) hs (hA z.1 a z.2) hc
    rw [canonicalWord_length]
    have hn : z.1.1.val ≠ 2*m := fun he ↦ h (Fin.ext he)
    omega

theorem weighted_limit (hK : IsCompact K) (hF : ∀ b,LowerFamily K m (F b))
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ K) :
    Tendsto (fun t ↦ weightedEnergy A c (fun a ↦ F a t) -
      balancedEnergy A (fun b y ↦ c y * F b t y)) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun a _ ↦ tendsto_finsetSum Finset.univ
    (fun z _ ↦ filtered_limit hK hF hA hc hcs a z))
  simpa only [weightedEnergy,Finset.sum_const_zero,Finset.sum_sub_distrib,filtered_sum] using ht

end ANNS.EllipticLocal
