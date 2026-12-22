module

public import ANNSUedaBridge.UnionConvex
public import ANNS.ChapterIII.FiberDiscClassification
public import ANNS.ChapterIII.KazamaLinearRestriction

/-! # ANNS IV.1.44. The natural topology on a radial domain. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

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
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

open OrderedCech.TopologicalComparison

theorem poly (A : Opens ℂ) :
    let _ := oneTopology P A
    PolynormableSpace ℂ (HOne P A) := by
  change let _ := Scalar.scalars P.total (domain P A) 1
         let _ := oneTopology P A
         PolynormableSpace ℂ (HOne P A)
  rw [← Scalar.compatible P.total (complex P) (domain P A) 1]
  exact natural_convex (X := Scalar.smooth P.total (complex P)) (Scalar.unitSheaf P.total) _

theorem identity (x : HOne P A) :
    restrictOne P (le_refl A) x = x :=
  Kazama.Suspension.restriction_refl (X:=Scalar.smooth P.total (complex P))
    (M:=Scalar.unitSheaf P.total) (n:=1) (P:=domain P A) x

theorem trans {E : Opens ℂ} (i : D ≤ A) (j : E ≤ D) (x : HOne P A) :
    restrictOne P j (restrictOne P i x) = restrictOne P (j.trans i) x :=
  (Bump.restriction_comp (M:=Scalar.unitSheaf P.total) (complex P) (q:=1)
    (domain_mono P j) (domain_mono P i) x).symm

end LinearTube
end
end ANNS.ChapterIV.JetTopology
