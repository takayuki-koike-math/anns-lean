module

public import ANNS.ChapterI.GreeneHarmonicJets
public import ANNS.ChapterI.SmoothLocalInverse

/-! # Smooth harmonic coordinates with identity differential
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

/-- A smooth diffeomorphism with harmonic components around each point, even
in dimension zero. The differential at the chosen point is the identity. -/
theorem Good.coordinates (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph (Chart n) (Chart n),x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      fderiv ℝ e x = ContinuousLinearMap.id ℝ (Chart n) ∧
      ∀ i : Fin n,EqOn (P.delta (fun y ↦ e y i)) 0 e.source := by
  choose V hv hx' _ f hf hz he using fun i : Fin n ↦ h.prescribe ho hx (LinearMap.proj i)
  let W := U ∩ ⋂ i,V i
  have hw : IsOpen W := ho.inter (isOpen_iInter_of_finite hv)
  have hs (i : Fin n) : W ⊆ V i := inter_subset_right.trans (iInter_subset _ i)
  have hxW : x ∈ W := ⟨hx,mem_iInter.mpr hx'⟩
  let g := fun y i ↦ f i y
  have hg : ContDiffOn ℝ ∞ g W := contDiffOn_pi.mpr fun i ↦ (hf i).mono (hs i)
  have hd (i : Fin n) : HasFDerivAt (f i) (ContinuousLinearMap.proj i : Chart n →L[ℝ] ℝ) x := by
    have ed : fderiv ℝ (f i) x = ContinuousLinearMap.proj i := by
      ext v
      exact LinearMap.congr_fun (he i) v
    rw [← ed]
    exact (((hf i).contDiffAt ((hv i).mem_nhds (hx' i))).differentiableAt (by simp)).hasFDerivAt
  have hg' : fderiv ℝ g x = ContinuousLinearMap.id ℝ (Chart n) := (hasFDerivAt_pi.mpr hd).fderiv
  obtain ⟨e,hx'',hs',he',hc,hc'⟩ := SmoothLocalInverse.exists_coordinates hw hg hxW
    ⟨ContinuousLinearEquiv.refl ℝ (Chart n),hg'.symm⟩
  refine ⟨e,hx'',hs'.trans inter_subset_left,hc,hc',?_,fun i ↦ ?_⟩
  · rw [funext he',hg']
  · rw [funext he']
    exact (hz i).mono (hs'.trans (hs i))

end Divergence

end ANNS.GreeneWu
