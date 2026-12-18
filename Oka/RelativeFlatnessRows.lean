module

public import Oka.RelativeFlatnessSection

/-! Canonical coordinates on stalks of finite tuple sheaves. -/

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

omit [Fintype I] in
def coords (X : AnalyticSpace) (I : Type) (x : X) :
    G X.scalars (tuples X.R I) x →ₗ[X.LocalRing x] (I → X.LocalRing x) :=
  LinearMap.pi fun i => (Nullstellensatz.unitEquiv X.scalars x).symm.toLinearMap.comp
    (linearStalk (TopDegree.coord X i) x)

omit [Fintype I] in
theorem coords_germ (x : X) (h : x ∈ U) (s : Row X.R I U) :
    coords X I x (ComplexStalk.germ X.scalars (tuples X.R I) h s) =
      fun i => StalkRing.germ X.R h (s i) := by
  funext i
  apply (Nullstellensatz.unitEquiv X.scalars x).injective
  change (Nullstellensatz.unitEquiv X.scalars x)
    ((Nullstellensatz.unitEquiv X.scalars x).symm
      (morph X.scalars x (TopDegree.coord X i)
        (ComplexStalk.germ X.scalars (tuples X.R I) h s))) = _
  rw [LinearEquiv.apply_symm_apply,morph_germ]
  exact (Nullstellensatz.unitMap_germ X.scalars h (s i)).symm

omit [Fintype I] in
theorem coords_global (x : X) (s : Sec (tuples X.R I) ⊤) :
    coords X I x (atGerm s x) = fun i => StalkRing.global X.R x (s i) :=
  coords_germ _ (show x ∈ (⊤ : Opens X) from trivial) s

theorem coords_basis (x : X) (j : I) :
    coords X I x (atGerm (TopDegree.basis X j) x) = Pi.basisFun (X.LocalRing x) I j := by
  rw [coords_global,Pi.basisFun_apply]
  funext i
  by_cases h : i = j
  · subst i
    simp [TopDegree.basis]
  · simp [TopDegree.basis,Pi.single_eq_of_ne h]
end Oka.Grauert.AnalyticSpace.RelativeFlatness
