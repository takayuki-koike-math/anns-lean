module

public import ANNS.ChapterIII.BumpFunctionOpen

/-! # ANNS III.2.181. The open mapping theorem for the actual spaces of holomorphic functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology

open scoped UniformConvergence
attribute [local instance] localCompact

theorem uniform_function (Y : Type) [TopologicalSpace Y] : IsUniformAddGroup C(Y,ℂ) := by
  let L : C(Y,ℂ) →+ (Y →ᵤ[{s | IsCompact s}] ℂ) :=
    ⟨⟨ContinuousMap.toUniformOnFunIsCompact,rfl⟩,fun _ _ => rfl⟩
  exact IsUniformInducing.isUniformAddGroup L
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing

omit [T2Space X] in
theorem frechet (l : Coordinates A) (U : Opens X) : Frechet ↥(space a U) := by
  let _ := uniform_function ↥U
  have countable : FirstCountableTopology ↥(space a U) :=
    Topology.IsInducing.firstCountableTopology (f := (space a U).subtype) .subtypeVal
  exact ⟨(space a U).toAddSubgroup.isUniformAddGroup,complete a l U,countable,inferInstance,
    inferInstance,inferInstanceAs (LocallyConvexSpace ℝ ((space a U).restrictScalars ℝ))⟩

theorem splitting (l : Coordinates A) (z : Controlled A (U ⊔ V))
    (r : DenseRange (difference a U V)) :
    Function.Surjective (difference a U V) ∧ IsOpenMap (difference a U V) :=
  Frechet.open_of_dense (E := ↥(space a U) × ↥(space a V)) (F := ↥(space a (U ⊓ V)))
    ((frechet a l U).prod (frechet a l V)) (frechet a l _) (difference a U V)
      (finite_difference a z) r

end ANNS.ChapterIII.Bumping.Runge
