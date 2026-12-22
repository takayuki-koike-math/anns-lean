module

public import ANNS.ChapterIII.KazamaNeighborhoodSystem

/-! # ANNS III.2.200. Restriction to the complement of the zero section on arbitrary neighborhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 872000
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

def remove (W : Around A hu) : localGroup A hu false W →ₗ[ℂ] localGroup A hu true W :=
  cutOpen A hu (part_le A hu W)

theorem remove_step (W L : Around A hu) (h : W ≤ L) (x : localGroup A hu false W) :
    remove A hu L (germRes A hu false W L h x) =
      germRes A hu true W L h (remove A hu W x) :=
  (cutOpen_comp A hu (part_mono A hu false h) (part_le A hu L) x).trans
    (cutOpen_comp A hu (part_le A hu W) (part_mono A hu true h) x).symm

def punctureGerms : neighborhoodLimit A hu false →ₗ[ℂ] neighborhoodLimit A hu true :=
  Module.DirectLimit.lift ℂ (Around A hu) (localGroup A hu false) (germRes A hu false)
    (fun W => (germ A hu true W).comp (remove A hu W)) (by
      intro W L h x
      exact (congrArg (germ A hu true L) (remove_step A hu W L h x)).trans
        (germ_step A hu true W L h (remove A hu W x)))

theorem punctureGerms_of (W : Around A hu) (x : localGroup A hu false W) :
    punctureGerms A hu (germ A hu false W x) = germ A hu true W (remove A hu W x) :=
  Module.DirectLimit.lift_of _ _ x

end ANNS.ChapterIII.Kazama.Suspension
