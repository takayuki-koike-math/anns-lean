module

public import ANNS.ChapterIII.PlaneCoverQuotients
public import ANNS.ChapterIII.UniformKoebe

/-! # ANNS III.2, p. 515. The Riemann surface alternatives for any universal cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

open AnalyticGeometry.CurveIndex Uniformization Tangent

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (b : A.Pure 1) {r : Y → X}

include b in
theorem classification (hp : IsCoveringMap r) [SimplyConnectedSpace Y] :
    Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) ∨
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo punctured) ∨ MarkedElliptic A ∨
      Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  by_cases hc : CompactSpace Y
  · have hs : Surjective r := by
      obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      intro x
      obtain ⟨z,hz⟩ := hp.comp_subtypeVal_pathComponent_surjective y x
      exact ⟨z,hz⟩
    let _ := hs.compactSpace hp.continuous
    exact .inl (projective_line_of_genus_zero b ((genus_zero_iff_compact_cover b hp).mpr hc))
  let _ := cover_lindelof hp
  let _ := covering_hausdorff hp
  rcases open_uniformization (Lift.pure A hp.isLocalHomeomorph b) hc with h|h
  · obtain ⟨e⟩ := h
    rcases plane_quotient (hp.comp_homeomorph e.symm.toHomeomorph) (change_source hp e.symm)
      with h|h|h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  exact .inr (.inr (.inr (.inr h)))

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
