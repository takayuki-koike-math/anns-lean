module

public import ANNS.ChapterIII.WeakLimitDescent

/-! # ANNS III.2.157 and 166. Closedness for compact convergence on reduced complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge.Singular

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology

open Oka.Grauert.Normalize Oka.Grauert.Cut ANNS.ChapterIII.SectionTopology
open scoped Oka.Grauert.Cut.Charts

attribute [local instance] localCompact

/-- The limit has zero obstruction since the obstruction is a continuous
    map to the separated section space of a coherent sheaf. -/
theorem obstruction_zero (t : limits a U) : obstruction a U t = 0 := by
  let D := system (X := ofReduced a) (quotient_coherent a)
  let _ := D.metric U
  have q : IsClosed {u : limits a U | obstruction a U u = 0} :=
    isClosed_eq (obstruction_continuous a D U) continuous_const
  obtain ⟨F,p,l⟩ := mem_closure_iff_seq_limit.mp
    (show t.val ∈ closure {f : C(U,ℂ) | Regular A f} from t.property)
  let w (n : ℕ) : limits a U := ⟨F n,subset_closure (p n)⟩
  have b : Tendsto w atTop (𝓝 t) := tendsto_subtype_rng.mpr l
  exact q.mem_of_tendsto b (Eventually.of_forall fun n => obstruction_of_regular a (w n) (p n))

include a in
/-- Uniform limits on compact subsets are holomorphic even at singular
    points. A continuous weakly holomorphic function alone need not be. -/
theorem closed (U : Opens X) : IsClosed {f : C(U,ℂ) | Regular A f} := by
  apply isClosed_of_closure_subset
  intro f h
  let t : limits a U := ⟨f,h⟩
  exact regular_of_obstruction a t (obstruction_zero a t)

theorem complete (U : Opens X) : CompleteSpace (space a U) :=
  (closed a U).completeSpace_coe

theorem frechet (U : Opens X) : Runge.Frechet ↥(space a U) := by
  let _ := uniform_function ↥U
  have countable : FirstCountableTopology ↥(space a U) :=
    Topology.IsInducing.firstCountableTopology (f := (space a U).subtype) .subtypeVal
  exact ⟨(space a U).toAddSubgroup.isUniformAddGroup,complete a U,countable,inferInstance,
    inferInstance,inferInstanceAs (LocallyConvexSpace ℝ ((space a U).restrictScalars ℝ))⟩

end ANNS.ChapterIII.Bumping.Runge.Singular
