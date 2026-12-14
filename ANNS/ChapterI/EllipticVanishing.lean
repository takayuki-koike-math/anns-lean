module

public import ANNS.ChapterI.EllipticLocalEstimate

/-! # Small error terms on a chart carrier

An L²-null majorant gives a local notion which does not constrain the
values outside K. No measurability assumptions outside the chart are
needed, and the majorants can be passed to the local principal estimate.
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
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {n : ℕ}

def Vanishes (K : Set (Chart n)) (F : ℕ → Chart n → ℂ) : Prop :=
  ∃ g : ℕ → L2Chart n, Tendsto (fun t ↦ ‖g t‖) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop,∀ᵐ y ∂volume, y ∈ K → ‖F t y‖ ≤ ‖g t y‖

variable {K : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

theorem Vanishes.of_ae (g : ℕ → L2Chart n) (ht : Tendsto (fun t ↦ ‖g t‖) atTop (𝓝 0))
    (he : ∀ t, g t =ᵐ[volume] F t) : Vanishes K F :=
  ⟨g,ht,Eventually.of_forall fun t ↦ (he t).mono (fun _ hy _ ↦ (congrArg norm hy).ge)⟩

theorem Vanishes.zero (K : Set (Chart n)) : Vanishes K (fun _ _ ↦ 0) := by
  apply Vanishes.of_ae (fun _ ↦ 0)
  · simp
  · exact fun _ ↦ Lp.coeFn_zero _ _ _

theorem Vanishes.congr (hf : Vanishes K F) (h : ∀ t, EqOn (F t) (G t) K) :
    Vanishes K G := by
  obtain ⟨g,ht,he⟩ := hf
  exact ⟨g,ht,he.mono fun t ht' ↦ ht'.mono (fun _ hy hx ↦ (congrArg norm (h t hx)).ge.trans (hy hx))⟩

theorem Vanishes.combine (hf : Vanishes K F) (hg : Vanishes K G)
    {H : ℕ → Chart n → ℂ} (hh : ∀ t,∀ y ∈ K, ‖H t y‖ ≤ ‖F t y‖ + ‖G t y‖) :
    Vanishes K H := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  refine ⟨fun t ↦ absVector (u t) + absVector (v t),?_,?_⟩
  · apply squeeze_zero (fun t ↦ norm_nonneg _)
      (fun t ↦ (norm_add_le _ _).trans_eq
        (congrArg₂ (· + ·) (absVector_norm (u t)) (absVector_norm (v t))))
    simpa only [zero_add] using hu.add hv
  · filter_upwards [hu',hv'] with t hut hvt
    filter_upwards [hut,hvt,absVector_add_ae (u t) (v t)] with y hy hz he hK
    exact (hh t y hK).trans ((add_le_add (hy hK) (hz hK)).trans_eq he.symm)

theorem Vanishes.add (hf : Vanishes K F) (hg : Vanishes K G) :
    Vanishes K (fun t y ↦ F t y + G t y) :=
  hf.combine hg (fun _ _ _ ↦ norm_add_le _ _)

theorem Vanishes.sub (hf : Vanishes K F) (hg : Vanishes K G) :
    Vanishes K (fun t y ↦ F t y - G t y) :=
  hf.combine hg (fun _ _ _ ↦ norm_sub_le _ _)

theorem Vanishes.mul (hf : Vanishes K F) (hK : IsCompact K)
    {c : Chart n → ℂ} (hc : ContinuousOn c K) :
    Vanishes K (fun t y ↦ c y * F t y) := by
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun t ↦ D • u t,?_,?_⟩
  · simp only [norm_smul]
    simpa using hu.const_mul ‖D‖
  · filter_upwards [he] with t ht
    filter_upwards [ht,Lp.coeFn_smul D (u t)] with y hy hz h
    rw [hz,Pi.smul_apply,norm_smul,norm_mul]
    exact mul_le_mul ((hD y h).trans (le_abs_self _)) (hy h) (norm_nonneg _) (norm_nonneg _)

theorem Vanishes.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Chart n → ℂ}
    (h : ∀ i, Vanishes K (f i)) : Vanishes K (fun t y ↦ ∑ i ∈ s,f i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Vanishes.zero K
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end ANNS.EllipticLocal
