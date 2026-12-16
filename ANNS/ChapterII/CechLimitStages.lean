module

public import ANNS.ChapterII.CechLimitModel

/-! # ANNS II.3.118. The actual images of the stages, with scalars restricted to the reals. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures


@[instance_reducible]
def reals (i : ℕ) : Module ℝ (P.stage i) := Module.restrictScalars ℝ ℂ _
attribute [local instance] reals

theorem scalarTower (i : ℕ) : IsScalarTower ℝ ℂ (P.stage i) :=
  IsScalarTower.restrictScalars ℝ ℂ _

theorem real_smul (i : ℕ) : ContinuousSMul ℝ (P.stage i) := by
  have := (P.frechet i).seminorms
  exact ⟨(Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

attribute [local instance] scalarTower real_smul

theorem convex (i : ℕ) : LocallyConvexSpace ℝ (P.stage i) := by
  have := (P.frechet i).seminorms
  exact (PolynormableSpace.withSeminorms ℂ _).toLocallyConvexSpace

theorem stage_group (i : ℕ) : IsUniformAddGroup (P.stage i) := (P.frechet i).uniform

variable [Module ℝ E] [IsScalarTower ℝ ℂ E]

def realEmbed (i : ℕ) := (P.embed i).restrictScalars ℝ
def realStep (i : ℕ) := (P.step i).restrictScalars ℝ
def images (i : ℕ) : Submodule ℝ E := (P.realEmbed i).range

theorem monotone : Monotone P.images := by
  apply monotone_nat_of_le_succ
  rintro i _ ⟨x,rfl⟩
  exact ⟨P.step i x,P.compatible i x⟩

theorem cover (x : E) : ∃ n, x ∈ P.images n := P.exhausts x

theorem real_compatible (i : ℕ) (x : P.stage i) :
    P.realEmbed (i+1) (P.realStep i x) = P.realEmbed i x := P.compatible i x

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
