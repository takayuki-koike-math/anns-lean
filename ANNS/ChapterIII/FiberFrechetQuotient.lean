module

public import ANNS.ChapterIII.FiberNaturalIso

/-! # ANNS III.2.209. A continuous linear lift from a Fréchet space, surjective modulo boundaries, is quotient on cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2690000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]
open Topology
variable [Countable I] {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [CompleteSpace E] [FirstCountableTopology E] [PolynormableSpace ℂ E]
variable (e : iSup U = W) (v : E →ₗ[ℂ] cycles (X := X) M U)

omit [Countable I] [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [CompleteSpace E] [FirstCountableTopology E] [PolynormableSpace ℂ E] in
theorem sum_surjective (h : Surjective (classMap (X := X) M e ∘ v)) (c : Continuous v) :
    Surjective ((show E →L[ℂ] cycles (X := X) M U from ⟨v,c⟩).coprod (delta (X := X) M U)) := by
  intro y
  obtain ⟨x,hx⟩ := h (classMap (X := X) M e y)
  have k : classMap (X := X) M e (y - v x) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hx.symm
  obtain ⟨w,hw⟩ := (derived_zero (X := X) M e _ (y - v x).property).mp k
  refine ⟨(x,w),?_⟩
  change v x + delta (X := X) M U w = y
  rw [show delta (X := X) M U w = y - v x from Subtype.ext hw, add_sub_cancel]

theorem realize (c : Continuous v) (h : Surjective (classMap (X := X) M e ∘ v)) :
    let _ := topology (X := X) M W
    IsQuotientMap (classMap (X := X) M e ∘ v) := by
  let _ := topology (X := X) M W
  let _ := atOpenScalars (X := X) M W 1
  let : CompleteSpace (cycles (X := X) M U) :=
    (Cech.outgoing (X := X) M U 1).isClosed_ker.completeSpace_coe
  let : IsUniformAddGroup (cycles (X := X) M U) :=
    (Cech.outgoing (X := X) M U 1).ker.toAddSubgroup.isUniformAddGroup
  let : ContinuousSMul ℝ (cycles (X := X) M U) := IsScalarTower.continuousSMul ℂ
  let : FirstCountableTopology (cycles (X := X) M U) :=
    Topology.IsInducing.firstCountableTopology
      (f := (Cech.outgoing (X := X) M U 1).ker.subtype) .subtypeVal
  have a := quotient_map (X := X) M e (Surjective.of_comp h)
  have b := open_sum _ _ (sum_surjective (X := X) M e v h c)
  have t := a.comp b
  have r : classMap (X := X) M e ∘
      (show E →L[ℂ] cycles (X := X) M U from ⟨v,c⟩).coprod (delta (X := X) M U) =
      (classMap (X := X) M e ∘ v) ∘ Prod.fst := by
    funext x
    change classMap (X := X) M e (v x.1 + delta (X := X) M U x.2) = _
    rw [map_add,classMap_delta,add_zero]
    rfl
  rw [r] at t
  exact t.of_comp continuous_fst (a.continuous.comp c)

end ANNS.ChapterIII.FiberExpansion.UnionOne

