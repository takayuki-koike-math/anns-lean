module

public import ANNS.ChapterIII.KazamaGermLift

/-! # ANNS III.2.200. Puncturing is an isomorphism on neighborhood germs under (233) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1180000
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

theorem puncture_tubeLeg (i : Radii) (x : stage hu false i) :
    punctureGerms A hu (tubeLeg A hu false i x) =
      tubeLeg A hu true i (forgetCentre hu i x) := by
  obtain ⟨s,rfl⟩ := (tubeModel A hu false i).surjective x
  rw [tubeLeg_model,punctureGerms_of,← tubeModel_remove,tubeLeg_model]

local instance : Nonempty Radii := ⟨index zero_lt_one⟩

theorem puncture_toGerms (x : Kazama.Limit hu false) :
    punctureGerms A hu (toGerms A hu false x) = toGerms A hu true (puncture hu x) := by
  obtain ⟨i,s,rfl⟩ := Module.DirectLimit.exists_of (G:=stage hu false)
    (f:=Kazama.transition hu false) x
  change punctureGerms A hu (toGerms A hu false (leg hu false i s)) =
    toGerms A hu true (puncture hu (leg hu false i s))
  rw [toGerms_leg,puncture_leg,toGerms_leg,puncture_tubeLeg]

variable (d : Bound u)

def germCoefficient (b : Bool) : neighborhoodLimit A hu b ≃ₗ[ℂ] ℂ :=
  (germEquiv A hu b).symm.trans (limitIso hu b d)

theorem germCoefficient_toGerms (b : Bool) (x : Kazama.Limit hu b) :
    germCoefficient A hu d b (toGerms A hu b x) = limitIso hu b d x :=
  congrArg (limitIso hu b d) ((germEquiv A hu b).symm_apply_apply x)

theorem germCoefficient_tube (b : Bool) (i : Radii) (f : Space (disc b (size i))) :
    germCoefficient A hu d b
      (tubeLeg A hu b i (proj (stable_disc hu b (size i)) f)) = coefficient f := by
  rw [← toGerms_leg,germCoefficient_toGerms,iso_coefficient]

theorem germCoefficient_restrict (x : neighborhoodLimit A hu false) :
    germCoefficient A hu d true (punctureGerms A hu x) = germCoefficient A hu d false x := by
  obtain ⟨y,rfl⟩ := toGerms_onto A hu false x
  rw [puncture_toGerms,germCoefficient_toGerms,germCoefficient_toGerms,iso_puncture]

include d in
theorem punctureGerms_bijective : Bijective (punctureGerms A hu) := by
  constructor
  · intro x y e
    apply (germCoefficient A hu d false).injective
    rw [← germCoefficient_restrict,← germCoefficient_restrict,e]
  intro y
  obtain ⟨x,h⟩ := (germCoefficient A hu d false).surjective (germCoefficient A hu d true y)
  exact ⟨x,(germCoefficient A hu d true).injective ((germCoefficient_restrict A hu d x).trans h)⟩

def punctureGermIso : neighborhoodLimit A hu false ≃ₗ[ℂ] neighborhoodLimit A hu true :=
  LinearEquiv.ofBijective _ (punctureGerms_bijective A hu d)

theorem punctureGermIso_of (W : Around A hu) (s : localGroup A hu false W) :
    punctureGermIso A hu d (germ A hu false W s) =
      germ A hu true W (cutOpen A hu (part_le A hu W) s) :=
  punctureGerms_of A hu W s

theorem germ_isomorphisms :
    ∃ i : neighborhoodLimit A hu false ≃ₗ[ℂ] neighborhoodLimit A hu true,
    ∃ j : neighborhoodLimit A hu true ≃ₗ[ℂ] ℂ,
      (∀ W s, i (germ A hu false W s) = germ A hu true W (cutOpen A hu (part_le A hu W) s)) ∧
      ∀ x, j (i x) = germCoefficient A hu d false x :=
  ⟨punctureGermIso A hu d,germCoefficient A hu d true,punctureGermIso_of A hu d,
    germCoefficient_restrict A hu d⟩

end ANNS.ChapterIII.Kazama.Suspension
