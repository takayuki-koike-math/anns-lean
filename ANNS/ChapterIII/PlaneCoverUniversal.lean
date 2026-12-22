module

public import ANNS.ChapterIII.PlaneCoverClassification
public import ANNS.ChapterI.MonoUniversal
public import ANNS.ChapterI.MonoSimple

/-! # ANNS III.2, p. 515. An actual covering of a Riemann surface, built with I.7.31. -/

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

open ANNS.CousinData.Flat

theorem simple_neighborhoods (A : Atlas X) : SimpleNeighborhoods X := by
  intro x
  let e := (A.chart x).e
  have hx : x ∈ e.source := A.mem x
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let W := ball (e x) r
  have hw : e x ∈ W := mem_ball_self hr
  let h : W ≃ₜ (e.symm '' W) := e.symm.homeomorphOfImageSubsetSource hs rfl
  let _ : ContractibleSpace W := (convex_ball _ _).contractibleSpace ⟨_,hw⟩
  let _ := h.symm.contractibleSpace
  exact ⟨_,e.symm.isOpen_image_of_subset_source isOpen_ball hs,
    ⟨_,hw,e.left_inv hx⟩,inferInstanceAs (SimplyConnectedSpace ↥(e.symm '' W))⟩

theorem universal_cover (A : Atlas X) [ConnectedSpace X] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : SimplyConnectedSpace Y) (p : Y → X),
      IsCoveringMap p := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let T := localPaths x (simple_neighborhoods A)
  exact ⟨T.Cover,inferInstance,T.universal,T.project,T.covering⟩

open Tangent

/-- Hyperbolicity in the sense used immediately after III.2.176. -/
def Hyperbolic (A : Atlas X) : Prop :=
  ∃ (p : disk → X) (hp : IsCoveringMap p), Lift.LocalBiholo A hp.isLocalHomeomorph diskAtlas

theorem alternatives [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (b : A.Pure 1) :
    Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) ∨
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo punctured) ∨ MarkedElliptic A ∨
      Hyperbolic A := by
  obtain ⟨Y,t,h,p,hp⟩ := universal_cover A
  refine (classification b hp).imp_right (Or.imp_right (Or.imp_right (Or.imp_right ?_)))
  rintro ⟨e⟩
  exact ⟨_,hp.comp_homeomorph e.symm.toHomeomorph,change_source hp e.symm⟩

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
