module

public import ANNSUeda.Normal

/-! # ANNS IV.8.13. Formal comparison from separate finite orders in the Diophantine case. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

open Ueda.Manuscript (infiniteType_iff_prepared)
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option linter.style.haveILetI false

theorem arithmetic_formal (hk : _root_.IsConnected C) (hu : Unitary hs hc)
    (d : Ordinary.EuclideanPicardMetric (Pic C)) (hd : Arithmetic hs hc hu d)
    (hi : InfiniteType C) (L : Ordinary.ExtensionOf (Pic C) (normal hs hc)) :
    FormalType hs hc L := by
  let hC := hs.reduced hc.isClosed
  let hlocal := hs.irreducible hc.isClosed
  let hmax : Background.CompactReducedNormRigidity X :=
    Ueda.Normalization.compactReducedNormRigidity_proved
  let hN := Background.surfacePointNoetherian_unconditional X
  let tr := Background.compactRiemannTriangulable_from_anns
  let B := facts X
  obtain ⟨Λ,hΛ,V,hV,T,Q₀,c,α,hc₀,hα,hlo,hmixed⟩ :=
    exists_diophantine_model_from_ordinary_picard_atCurve B
      (Background.surfaceFlatNeighborhoodExtension X) hN hmax C hC hc (Pic C) _
      (presentation hs hc) hu (Background.unitaryPresentation_of_anns tr C hC hc hlocal)
      d hd (Background.reducedCurveNormalization_proved X)
      (Background.curveMetric_of_anns tr C hC hc hlocal)
      (fun Y => Background.riemannMetric_of_anns tr Y.Source)
      Background.flatHomExponential_proved
      (fun Y => Ueda.smoothUniformUeda_proved (Background.riemannMetric_of_anns tr Y.Source)
        Background.flatHomExponential_proved) hk hlocal
  letI := hΛ
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hc
  obtain ⟨R,hR,H,t,A,G,N,D,Q,c',hc',hlower,heq,_⟩ := hmixed
  letI := hR
  let F := recoveredCenterFraming B hC V hV T
  let M := F.extendedFraming H
  let P := G.diophantinePrepared M.scalar M.frame M.unit
    (G.cover.lawOfAmbientCocycle M.transition) hN hmax hC hc Q hlocal c' α hc' hlower
  have he : Formal.normalLineClass P = H.normalModel.formalClass :=
    Formal.normalLineClass_of_ambient_refinement P H.domain H.isOpen H.covers H.transition
      G.cover.source G.cover.subordinate (by intro i j p;rfl)
  have hext := constructed_extension_matches_arbitrary B hC V hV T (Pic C) _
    (presentation hs hc) hmax hc H L
  have hj := infiniteType_iff_prepared B.cartier B.reduced P hC L.val
    G.cover.center_has_empty_interior (he.trans hext)
  exact hj.mpr (heq.mpr (Prepared.infinite P hs hi (fun _ => trivial)))

end
end ANNS.ChapterIV.SmoothCurve
