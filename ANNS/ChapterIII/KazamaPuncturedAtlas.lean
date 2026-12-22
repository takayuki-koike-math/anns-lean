module

public import ANNS.ChapterIII.KazamaOpenStein
public import ANNS.ChapterIII.KazamaSeamReduction

/-! # ANNS III.2.203. The two Stein charts on the punctured suspension itself -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Punctured

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open OpenModel
set_option maxRecDepth 5700

abbrev M := domain A hu starPlane
abbrev model := restrictedAtlas A hu starPlane

abbrev P : Opens (M A hu) := inside (M A hu) (firstRegion A hu starPlane)
abbrev Q : Opens (M A hu) := inside (M A hu) (secondRegion A hu starPlane)
abbrev PQ : Opens (M A hu) := P A hu ⊓ Q A hu

theorem cover : P A hu ⊔ Q A hu = ⊤ := inside_top (M A hu)

theorem complex : IsComplexSpace (model A hu).object := example_2_31_i (restricted_manifold A hu _)

theorem left_stein : SteinSpace ((model A hu).object.restrict (P A hu)) :=
  stein_view (atlas A hu) (M A hu) (firstRegion A hu starPlane) le_sup_left
    (first_stein A hu starPlane)

theorem right_stein : SteinSpace ((model A hu).object.restrict (Q A hu)) :=
  stein_view (atlas A hu) (M A hu) (secondRegion A hu starPlane) le_sup_right
    (second_stein A hu starPlane)

theorem overlap_stein : SteinSpace ((model A hu).object.restrict (PQ A hu)) :=
  stein_view (atlas A hu) (M A hu) (intersection A hu starPlane)
    (inf_le_left.trans le_sup_left) (intersection_stein A hu circular_star)

def onM (W : Opens (Total A hu)) (f : O A hu W) :
    (model A hu).Ring (inside (M A hu) W) := lower (atlas A hu) (M A hu) W (asRing A hu f)

theorem onM_eval (f : O A hu W) (v : inside (M A hu) W) :
    (onM A hu W f).val v = pointValue A hu f (OpenModel.drop (M A hu) W v) :=
  lower_val _ _ _ _ v

def fromM (W : Opens (Total A hu)) (i : W ≤ M A hu)
    (s : (model A hu).Ring (inside (M A hu) W)) : O A hu W :=
  OpenModel.raise (atlas A hu) (M A hu) W i s

theorem recover (i : W ≤ M A hu) (s : (model A hu).Ring (inside (M A hu) W)) :
    onM A hu W (fromM A hu W i s) = s :=
  (identify (atlas A hu) (M A hu) W i).apply_symm_apply s

end ANNS.ChapterIII.Kazama.Suspension.Punctured
