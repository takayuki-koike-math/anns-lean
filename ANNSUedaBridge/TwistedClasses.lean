module

public import ANNSUedaBridge.TwistedValues

/-! # ANNS IV.3.7. Scalar-linear lifting from twisted cycles to derived cohomology -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
namespace PolynomialLift

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open UedaEstimate UedaEstimate.Bundle
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable (B : ComplexGeometry.Atlas X) {a : Edges U Torus}
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i))
variable {W : Opens X} {i j k : I} {s : I → X → ℂ} {l m : I → I → X → ℂ}
open Coherence ANNS.NonnegativeCohomology
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert.AnalyticSpace
variable (S : IsComplexSpace B.object)

abbrev cycles (M : Modules.Mod B.object.space.toRingedSpace)
    [SectionTopology.Cech.Models (X := Scalar.smooth B S) M] (U : I → Opens X) :=
  UnionOne.cycles (X := Scalar.smooth B S) M U

variable (M) [SectionTopology.Cech.Models (X := Scalar.smooth B S) M]
  (q : OrderedCech.Leray (CechOne.ab M) U)


def compare (q : OrderedCech.Leray (CechOne.ab M) U) : UnionOne.quotient (X := Scalar.smooth B S) M U ≃ₗ[ℂ] Serre.Group B M 1 := by
  let _ : Module ℂ (SectionTopology.Cech.derivedGroup (X := Scalar.smooth B S) M 1) :=
    CartanSerre.scalarModule M (Scalar.smooth B S).scalars 1
  let f := SectionTopology.Cech.derived (X := Scalar.smooth B S) M q 1
  refine
    { toFun := fun z => f z
      invFun := fun z => f.symm z
      left_inv := fun z => f.symm_apply_apply z
      right_inv := fun z => f.apply_symm_apply z
      map_add' := fun z w => f.map_add z w
      map_smul' := ?_ }
  intro c z
  refine (f.map_smul c z).trans ?_
  exact congrArg (fun m : Module ℂ ((Underlying.D (structureSheaf B.object) 1).obj M) =>
    @SMul.smul ℂ _ m.toSMul c (f z))
    (congrArg (fun t => CartanSerre.scalarModule M t 1) (Scalar.smooth_scalars B S))

def project (q : OrderedCech.Leray (CechOne.ab M) U) : cycles B S M U →ₗ[ℂ] Serre.Group B M 1 :=
  (compare B M S q).toLinearMap.comp
    (UnionOne.projection (X := Scalar.smooth B S) M U)

theorem onto : Surjective (project B M S q) :=
  (compare B M S q).surjective.comp (UnionOne.onto_cycles (X := Scalar.smooth B S) M U)

theorem project_eq (z : cycles B S M U) :
    project B M S q z = CechOne.derived M q.1 z.val z.property := by
  apply (Underlying.compare M 1).injective
  have e := SectionTopology.Cech.derived_compare (X := Scalar.smooth B S) M q 1
    (UnionOne.projection (X := Scalar.smooth B S) M U z)
  refine e.trans ?_
  rw [CechOne.derived,CechOne.inject,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  exact congrArg (kappa (CechOne.ab M) 1 q.1)
    (SectionTopology.Cech.ordered_class (X := Scalar.smooth B S) M U 1 z)

end PolynomialLift
end
end ANNS.ChapterIV.JetTopology
