module

public import ANNS.ChapterIII.KazamaLocalPuncture

/-! # ANNS III.2.200. The family of models for cohomology on disc and punctured disc domains -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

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
open ANNS.ChapterII
variable {b : Bool}
attribute [local instance] openModule

def modelAt (e : W = domain A hu U) : openGroup A hu W ≃ₗ[ℂ] Coker (c hu) :=
  (openCongr A hu e).trans (toCoker A hu c)

theorem model_natural (d : Circular V) (e : W = domain A hu U)
    (f : L = domain A hu V) (k : L ≤ W) (h : V ≤ U) (x : openGroup A hu W) :
    modelAt A hu d f (cutOpen A hu k x) = Kazama.res (c hu) (d hu) h (modelAt A hu c e x) := by
  have p := domain_mono A hu h
  have v : cutOpen A hu f.ge (cutOpen A hu k x) =
      cutOpen A hu p (cutOpen A hu e.ge x) :=
    (cutOpen_comp A hu k f.ge x).trans (cutOpen_comp A hu e.ge p x).symm
  exact (congrArg (toCoker A hu d) v).trans (toCoker_res A hu c d h _)

def tubeModel (b : Bool) (i : Radii) :
    localGroup A hu b (tubes A hu i) ≃ₗ[ℂ] stage hu b i :=
  modelAt A hu (circular_disc b (size i)) (part_tube A hu b i)

theorem tubeModel_step (b : Bool) (i j : Radii) (h : i ≤ j)
    (x : localGroup A hu b (tubes A hu i)) :
    tubeModel A hu b j (germRes A hu b _ _ (tubes_mono A hu h) x) =
      Kazama.transition hu b i j h (tubeModel A hu b i x) :=
  model_natural A hu (circular_disc b (size i)) (circular_disc b (size j))
    (part_tube A hu b i) (part_tube A hu b j) (part_mono A hu b (tubes_mono A hu h))
    (narrow b (size_mono h)) x

theorem tubeModel_remove (i : Radii) (x : localGroup A hu false (tubes A hu i)) :
    tubeModel A hu true i (remove A hu _ x) = forgetCentre hu i (tubeModel A hu false i x) :=
  model_natural A hu (circular_disc false (size i)) (circular_disc true (size i))
    (part_tube A hu false i) (part_tube A hu true i) (part_le A hu _)
    (delete_zero (size i)) x

end ANNS.ChapterIII.Kazama.Suspension
