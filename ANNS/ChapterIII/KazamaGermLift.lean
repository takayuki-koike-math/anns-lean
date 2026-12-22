module

public import ANNS.ChapterIII.KazamaTubeComparison

/-! # ANNS III.2.200. Passing from the Laurent quotients to the neighborhood direct limits -/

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

variable (b : Bool)

def tubeLeg (i : Radii) : stage hu b i →ₗ[ℂ] neighborhoodLimit A hu b :=
  (germ A hu b (tubes A hu i)).comp (tubeModel A hu b i).symm.toLinearMap

theorem tubeLeg_model (i : Radii) (x : localGroup A hu b (tubes A hu i)) :
    tubeLeg A hu b i (tubeModel A hu b i x) = germ A hu b (tubes A hu i) x :=
  congrArg (germ A hu b (tubes A hu i)) ((tubeModel A hu b i).symm_apply_apply x)

theorem tubeLeg_res (i j : Radii) (h : i ≤ j) (x : stage hu b i) :
    tubeLeg A hu b j (Kazama.transition hu b i j h x) = tubeLeg A hu b i x := by
  obtain ⟨s,rfl⟩ := (tubeModel A hu b i).surjective x
  rw [← tubeModel_step,tubeLeg_model,tubeLeg_model,germ_step]

def toGerms : Kazama.Limit hu b →ₗ[ℂ] neighborhoodLimit A hu b :=
  Module.DirectLimit.lift ℂ Radii (stage hu b) (Kazama.transition hu b)
    (tubeLeg A hu b) (tubeLeg_res A hu b)

theorem toGerms_leg (i : Radii) (x : stage hu b i) :
    toGerms A hu b (leg hu b i x) = tubeLeg A hu b i x := Module.DirectLimit.lift_of _ _ x

theorem shrink_to_tube (x : neighborhoodLimit A hu b) :
    ∃ i : Radii, ∃ s, germ A hu b (tubes A hu i) s = x := by
  obtain ⟨W,s,rfl⟩ := of_neighborhood A hu b x
  obtain ⟨i,h⟩ := tubes_cofinal A hu W
  exact ⟨i,_,germ_step A hu b W _ h s⟩

theorem toGerms_onto : Surjective (toGerms A hu b) := by
  intro x
  obtain ⟨i,s,rfl⟩ := shrink_to_tube A hu b x
  exact ⟨_,(toGerms_leg A hu b i _).trans (tubeLeg_model A hu b i s)⟩

theorem tubeLeg_zero {i : Radii} {x : stage hu b i} (h : tubeLeg A hu b i x = 0) :
    ∃ j, ∃ k : i ≤ j, Kazama.transition hu b i j k x = 0 := by
  obtain ⟨s,rfl⟩ := (tubeModel A hu b i).surjective x
  rw [tubeLeg_model] at h
  obtain ⟨W,hW,e⟩ := zero_on_smaller A hu b h
  obtain ⟨j,hj⟩ := tubes_cofinal A hu W
  obtain ⟨k,p,q⟩ := exists_ge_ge i j
  have t : W ≤ tubes A hu k := hj.trans (tubes_mono A hu q)
  refine ⟨k,p,?_⟩
  rw [← tubeModel_step,← step_comp A hu b _ _ _ hW t,e,map_zero,map_zero]

local instance : Nonempty Radii := ⟨index zero_lt_one⟩

theorem toGerms_injective : Injective (toGerms A hu b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨i,s,rfl⟩ := Module.DirectLimit.exists_of (G:=stage hu b) (f:=Kazama.transition hu b) x
  have d : tubeLeg A hu b i s = 0 := (toGerms_leg A hu b i s).symm.trans h
  obtain ⟨j,k,e⟩ := tubeLeg_zero A hu b d
  exact (leg_res hu b i j k s).symm.trans ((congrArg (leg hu b j) e).trans (map_zero _))

def germEquiv : Kazama.Limit hu b ≃ₗ[ℂ] neighborhoodLimit A hu b :=
  LinearEquiv.ofBijective (toGerms A hu b) ⟨toGerms_injective A hu b,toGerms_onto A hu b⟩

end ANNS.ChapterIII.Kazama.Suspension
