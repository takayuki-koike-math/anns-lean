module

public import ANNS.ChapterIII.PlaneCoverUniversal
public import ANNS.ChapterIII.ProjectivePointChart

/-! # ANNS III.2, p. 515. Entire curves and the hyperbolic alternative. -/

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

open Tangent

def EntireRigid (A : Atlas X) : Prop :=
  ∀ f : ℂ → X, line.Regular A f → ∀ z w, f z = f w

theorem rigid [ConnectedSpace X] (h : Hyperbolic A) : EntireRigid A := by
  rintro f hf z w
  obtain ⟨q,hq,ha⟩ := h
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨a,ha'⟩ := hq.comp_subtypeVal_pathComponent_surjective origin (f 0)
  obtain ⟨g,⟨_,hg⟩,_⟩ := hq.existsUnique_continuousMap_lifts ⟨f,hf.continuous⟩ 0 a ha'
  have he : q ∘ g = f := hg
  have hh := Lift.unique A hq.isLocalHomeomorph ha
  have hr : line.Regular diskAtlas g := by
    intro y
    have h' : line.RegularAt (Lift.atlas A hq.isLocalHomeomorph) g y :=
      Lift.lift A hq.isLocalHomeomorph g.continuous.continuousAt (by rw [he]; exact hf y)
    exact (hh.2 _).comp h'
  rw [← he]
  exact congrArg q (disk_liouville hr z w)

theorem not_rigid_torus (L : Submodule ℤ ℂ) [DiscreteTopology L] :
    ¬EntireRigid (Elliptic.model L) := by
  intro h
  have hs (z : ℂ) : z ∈ L := (QuotientAddGroup.eq_zero_iff (N := L.toAddSubgroup) z).mp
    (h _ (project_regular L) z 0)
  let g : ℂ → L := fun z => ⟨z,hs z⟩
  have hc : Continuous g := continuous_id.subtype_mk _
  have hl : IsLocallyConstant (Subtype.val ∘ g) := ((IsLocallyConstant.iff_continuous g).mpr hc).comp _
  exact zero_ne_one (hl.apply_eq_of_preconnectedSpace 0 1)

theorem EntireRigid.transport (h : EntireRigid A) (e : A.Biholo B) : EntireRigid B :=
  fun _ hf _ _ => e.e.symm.injective (h _ (e.inv.comp hf) _ _)

theorem not_rigid_punctured : ¬EntireRigid punctured := by
  intro h
  have hs : Surjective (wind 1) := by
    intro y
    obtain ⟨s,_,he⟩ := local_log one_ne_zero y
    exact ⟨s y,he.eq_of_nhds⟩
  obtain ⟨z,hz⟩ := hs ⟨1,one_ne_zero⟩
  obtain ⟨w,hw⟩ := hs ⟨2,by change (2 : ℂ) ≠ 0; norm_num⟩
  have he := congrArg Subtype.val (hz.symm.trans ((h _ (winding _) z w).trans hw))
  change (1 : ℂ) = 2 at he
  norm_num at he

theorem not_rigid_sphere : ¬EntireRigid (ProjectiveAtlas.standard 1) := by
  intro h
  have hi : Injective (ProjectiveMetric.affinePoint 0) :=
    LeftInverse.injective (ProjectiveMetric.Annuli.coord_affine 0)
  exact zero_ne_one (hi (h _ (AnalyticGeometry.PointOnLine.affine_regular 0) 0 1))

theorem hyperbolic_iff [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (b : A.Pure 1) :
    Hyperbolic A ↔ EntireRigid A := by
  refine ⟨rigid,fun h => ?_⟩
  rcases alternatives b with h₁|h₂|h₃|⟨τ,L,hd,_,_,⟨e⟩⟩|he
  · exact (not_rigid_sphere (h.transport h₁.some)).elim
  · exact (zero_ne_one ((h.transport h₂.some) _ (identity line) 0 1)).elim
  · exact (not_rigid_punctured (h.transport h₃.some)).elim
  · exact (not_rigid_torus L (h.transport e.symm)).elim
  exact he

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
