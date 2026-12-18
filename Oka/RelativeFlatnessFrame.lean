module

public import Oka.RelativeFlatnessRows

/-! The finite tuple sheaf has free stalks, functorially identified with coordinate functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

theorem coords_bijective (X : AnalyticSpace) (I : Type) [Fintype I] (x : X) :
    Function.Bijective (coords X I x) := by
  let z := fun j : I => atGerm (TopDegree.basis X j) x
  let l := Fintype.linearCombination (X.LocalRing x) z
  have s : Function.Surjective l := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
    exact (spans_iff _).mp (TopDegree.tuple_generators X I) x
  have r : (coords X I x).comp l = LinearMap.id := by
    apply (Pi.basisFun (X.LocalRing x) I).ext
    intro j
    have u : l (Pi.basisFun (X.LocalRing x) I j) = z j := by
      rw [Pi.basisFun_apply,Fintype.linearCombination_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ ne
        simp [Pi.single_eq_of_ne ne]
      · simp
    rw [LinearMap.comp_apply,u]
    exact coords_basis x j
  have t : Function.LeftInverse (coords X I x) l := fun v => LinearMap.congr_fun r v
  exact ⟨fun y w e => by
    obtain ⟨a,rfl⟩ := s y
    obtain ⟨b,rfl⟩ := s w
    rw [t a,t b] at e
    rw [e],t.surjective⟩

def tupleEquiv (X : AnalyticSpace) (I : Type) [Fintype I] (x : X) :
    G X.scalars (tuples X.R I) x ≃ₗ[X.LocalRing x] (I → X.LocalRing x) :=
  LinearEquiv.ofBijective _ (coords_bijective X I x)

theorem tuple_free (X : AnalyticSpace) (I : Type) [Fintype I] (x : X) :
    Module.Free (X.LocalRing x) (G X.scalars (tuples X.R I) x) :=
  Module.Free.of_equiv (tupleEquiv X I x).symm
end Oka.Grauert.AnalyticSpace.RelativeFlatness
