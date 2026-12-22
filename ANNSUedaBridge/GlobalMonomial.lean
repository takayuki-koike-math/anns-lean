module

public import ANNSUedaBridge.BasePowerFunctions
public import ANNS.ChapterIII.FiberLinePower

/-! # ANNS IV.3.2 and IV.3.7, degree zero. A monomial with a twisted coefficient is holomorphic on the total space -/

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



namespace FunctionsZero
open TwistSections
variable {n : ℕ}
local notation "S₀" => Line.baseSpace (B := B)

def monomial (v : Global P u p n) (y : Total V) :=
  value P u p v (index P y.proj) y.proj * coord P u (index P y.proj) y ^ n

include h

theorem monomial_at (v : Global P u p n) (hi : z.proj ∈ P.U i) :
    monomial P u p v z = value P u p v i z.proj * coord P u i z ^ n := by
  rw [monomial,p.overlap u h (index_mem P z.proj) hi,mul_pow,
    ← value_law P u p v (index_mem P z.proj) hi]
  ring

theorem monomial_insert (v : Global P u p n) (hi : x ∈ P.U i) (w : ℂ) :
    monomial P u p v (Line.insert P u i x w) = value P u p v i x * w^n := by
  rw [monomial_at P u h p v (z:=Line.insert P u i x w) hi,coord_insert P u hi]
  rfl

theorem monomial_good (v : Global P u p n) (y : Total V) :
    P.total.Good (monomial P u p v) y := by
  obtain ⟨i,hi⟩ := P.cover y.proj
  have a : P.total.Good (fun z => value P u p v i z.proj) y :=
    (value_hol P u p v i y.proj hi).comp (P.projection y)
  have c := coord_good P u (z:=y) (i:=i) hi
  have e : P.total.Good (fun z => value P u p v i z.proj * coord P u i z ^ n) y :=
    a.mul (AnalyticAt.pow c n)
  apply e.congr
  filter_upwards [(P.projection y).1.eventually ((P.U i).isOpen.eventually_mem hi)] with z hz
  exact (monomial_at P u h p v hz).symm

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
