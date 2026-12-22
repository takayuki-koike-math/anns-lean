module

public import ANNS.ChapterIII.KazamaOperator
public import ANNS.ChapterIII.CompactSuprema

/-! # ANNS III.2.198. Open mapping for the closed range and Serre's finite codimension criterion on the actual function space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence

local instance loc (U : Opens ℂ) : LocallyCompactSpace ↥U := U.isOpen.locallyCompactSpace

theorem uniform_addition (U : Opens ℂ) : IsUniformAddGroup C(↥U,ℂ) := by
  let L : C(↥U,ℂ) →+ (↥U →ᵤ[{s | IsCompact s}] ℂ) :=
    ⟨⟨ContinuousMap.toUniformOnFunIsCompact,rfl⟩,fun _ _ => rfl⟩
  exact IsUniformInducing.isUniformAddGroup L
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing

scoped instance uni (U : Opens ℂ) : IsUniformAddGroup (Hol U) := by
  let := uniform_addition U
  exact (Hol U).toAddSubgroup.isUniformAddGroup

scoped instance poly (U : Opens ℂ) : PolynormableSpace ℂ (Hol U) :=
  (CompactOpen.compact_seminorms (Hol U) (CompactExhaustion.choice ↥U)).toPolynormableSpace

scoped instance realAction (U : Opens ℂ) : ContinuousSMul ℝ (Hol U) :=
  IsScalarTower.continuousSMul ℂ

scoped instance first (U : Opens ℂ) : FirstCountableTopology (Hol U) :=
  IsInducing.firstCountableTopology (f := (Hol U).subtype) .subtypeVal

section General
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E]
    [CompleteSpace E] [FirstCountableTopology E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]

theorem onto_range (f : E →L[ℂ] E) (h : IsClosed (f.range : Set E)) :
    IsOpenMap f.rangeRestrict := by
  let : CompleteSpace f.range := h.isComplete.completeSpace_coe
  let : IsUniformAddGroup f.range := f.range.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology f.range :=
    IsInducing.firstCountableTopology (f:=f.range.subtype) .subtypeVal
  let : ContinuousSMul ℝ f.range := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  apply FrechetOpen.isOpenMap_frechet (f.rangeRestrict.restrictScalars ℝ)
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

end General

/-- The same subspace with the additive group as the single source of its additive monoid.
This keeps the standard quotient module and the compact-open topology definitionally compatible. -/
def Space (U : Opens ℂ) := ↥(Hol U)

instance group (U : Opens ℂ) : AddCommGroup (Space U) := (Hol U).addCommGroup
instance modC (U : Opens ℂ) : Module ℂ (Space U) := (Hol U).module
instance modR (U : Opens ℂ) : Module ℝ (Space U) := inferInstanceAs (Module ℝ ↥(Hol U))
instance tower (U : Opens ℂ) : IsScalarTower ℝ ℂ (Space U) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ↥(Hol U))
instance uniform (U : Opens ℂ) : UniformSpace (Space U) := inferInstanceAs (UniformSpace ↥(Hol U))
instance uniformGroup (U : Opens ℂ) : IsUniformAddGroup (Space U) := uni U
instance contC (U : Opens ℂ) : ContinuousSMul ℂ (Space U) :=
  inferInstanceAs (ContinuousSMul ℂ ↥(Hol U))
instance contR (U : Opens ℂ) : ContinuousSMul ℝ (Space U) := realAction U
instance polySpace (U : Opens ℂ) : PolynormableSpace ℂ (Space U) := poly U
instance t2 (U : Opens ℂ) : T2Space (Space U) := inferInstanceAs (T2Space ↥(Hol U))
instance countable (U : Opens ℂ) : FirstCountableTopology (Space U) := first U
instance complete (U : Opens ℂ) : CompleteSpace (Space U) := hol_complete U

def operator (p : stable u U) : Space U →L[ℂ] Space U := D p

abbrev Coker (p : stable u U) := Space U ⧸ (operator p).range

theorem if_closed (p : stable u U) (h : IsClosed ((operator p).range : Set (Space U))) :
    IsOpenMap (operator p).rangeRestrict := onto_range (operator p) h

theorem if_finite (p : stable u U) (h : FiniteDimensional ℂ (Coker p)) :
    IsClosed ((operator p).range : Set (Space U)) :=
  FiniteCodimension.closed_range_frechet (operator p)

theorem if_hausdorff (p : stable u U) (h : T2Space (Coker p)) :
    IsClosed ((operator p).range : Set (Space U)) := by
  have c := (operator p).range.continuous_mkQ
  convert (isClosed_singleton (x:=(0:Coker p))).preimage c using 1
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).symm

end ANNS.ChapterIII.Kazama

