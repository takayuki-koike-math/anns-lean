module

public import ANNS.ChapterIII.BumpFiniteDifference

/-! # ANNS III.2.181. Applying I.6.55 with the underlying real locally convex structure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Set Filter
open scoped Topology UniformConvergence
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [Module ℝ G] [IsScalarTower ℝ ℂ G]

/-- The properties of the compact convergence uniformity used below. -/
structure Frechet (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [Module ℝ E] : Prop where
  uniform : IsUniformAddGroup E
  complete : CompleteSpace E
  countable : FirstCountableTopology E
  separated : T2Space E
  smul : ContinuousSMul ℂ E
  convex : LocallyConvexSpace ℝ E

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] in
theorem Frechet.prod (e : Frechet E) (f : Frechet F) : Frechet (E × F) := by
  obtain ⟨_,_,_,_,_,_⟩ := e
  obtain ⟨_,_,_,_,_,_⟩ := f
  constructor <;> infer_instance

theorem Frechet.closed_range (e : Frechet E) (f : Frechet F) (d : E →L[ℂ] F)
    (q : FiniteCodim d.range) : IsClosed (d.range : Set F) := by
  obtain ⟨_,_,_,_,_,_⟩ := e
  obtain ⟨_,_,_,_,_,_⟩ := f
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  let _ : FiniteDimensional ℂ (F ⧸ d.range) := q
  obtain ⟨V,h⟩ := d.range.exists_isCompl
  let : FiniteDimensional ℂ V := (d.range.quotientEquivOfIsCompl V h).finiteDimensional
  let : CompleteSpace V := V.isComplete_of_finiteDimensional.completeSpace_coe
  let : IsUniformAddGroup V := V.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology V :=
    Topology.IsInducing.firstCountableTopology (f := V.subtype) .subtypeVal
  let : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ V := inferInstanceAs (LocallyConvexSpace ℝ (V.restrictScalars ℝ))
  exact ANNS.FiniteCodimension.closed_range_of_open_coprod d V h
    (ANNS.FrechetOpen.isOpenMap_frechet ((d.coprod V.subtypeL).restrictScalars ℝ)
      (ANNS.FiniteCodimension.coprod_surjective d V h))

theorem Frechet.open_of_dense (e : Frechet E) (f : Frechet F) (d : E →L[ℂ] F)
    (q : FiniteCodim d.range) (r : DenseRange d) : Function.Surjective d ∧ IsOpenMap d := by
  have h := e.closed_range f d q
  obtain ⟨_,_,_,_,_,_⟩ := e
  obtain ⟨_,_,_,_,_,_⟩ := f
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  have surj : Function.Surjective d := by
    intro x
    exact closure_minimal (Subset.rfl : range d ⊆ (d.range : Set F)) h (r x)
  exact ⟨surj,ANNS.FrechetOpen.isOpenMap_frechet (d.restrictScalars ℝ) surj⟩

end ANNS.ChapterIII.Bumping.Runge

