module

public import ANNS.ChapterI.CompactZeroExtension
public import ANNS.ChapterI.HalfSpaceStokes
public import ANNS.ChapterI.BoxBoundaryCurrents

/-! # Stokes in a local boundary chart

The form is smooth only on an ambient open neighborhood, with relative support
in a compact subset of that neighborhood. A proved compact zero extension gives
the formula on its intersection with a half-space, retaining the actual
restricted boundary trace and its outward sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.BoxFormStokes

variable {n : ℕ} (i : Fin (n+1)) (η : Model n → Form n)
    {U K : Set (Model n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hη : ContDiffOn ℝ ∞ η U) (hs : ∀ x ∈ U,x ∉ K → η x=0)

include hU hK hKU hη hs in
theorem local_halfSpace_stokes :
    (∫ x in U ∩ halfSpace i,extDeriv η x (frame n))=
      -(∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},faceCoefficient n i (η (i.insertNth 0 y))) := by
  let g := U.indicator η
  have hg := LocalCalculus.contDiff_indicator hU hK.isClosed hKU hη hs
  have hgK := LocalCalculus.hasCompactSupport_indicator hK hs
  have hgs : tsupport g ⊆ U := (LocalCalculus.indicator_tsupport_subset hK.isClosed hs).trans hKU
  have hdiff : (fun x ↦ extDeriv g x (frame n))=U.indicator (fun x ↦ extDeriv η x (frame n)) := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      have he : g =ᶠ[𝓝 x] η := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact indicator_of_mem hy η
      exact congrArg (fun a ↦ a (frame n)) he.extDeriv_eq
    · rw [indicator_of_notMem hx]
      have hz : extDeriv g x=0 := by
        by_contra hn
        exact hx (hgs (ExteriorDerivative.tsupport_extDeriv_subset _ ℂ n g (subset_tsupport _ hn)))
      rw [hz]
      rfl
  let V : Set (Fin n → ℝ) := {y | i.insertNth 0 y ∈ U}
  have hV : MeasurableSet V := hU.measurableSet.preimage
    (faceMap_smooth n i 0).continuous.measurable
  have hface : (fun y ↦ faceCoefficient n i (g (i.insertNth 0 y)))=
      V.indicator (fun y ↦ faceCoefficient n i (η (i.insertNth 0 y))) := by
    funext y
    by_cases hy : i.insertNth 0 y ∈ U
    · rw [show g (i.insertNth 0 y)=η (i.insertNth 0 y) from indicator_of_mem hy η,
        indicator_of_mem (show y ∈ V from hy)]
    · rw [show g (i.insertNth 0 y)=0 from indicator_of_notMem hy η,map_zero,
        indicator_of_notMem (show y ∉ V from hy)]
  have H := halfSpace_stokes i g hg hgK
  rw [hdiff,hface,integral_indicator hV] at H
  rw [integral_indicator hU.measurableSet,Measure.restrict_restrict hU.measurableSet] at H
  exact H

end ANNS.BoxFormStokes
