module

public import ANNSUedaBridge.GlobalMonomial
public import ANNSUedaBridge.BaseTerm
public import ANNSUedaBridge.GlobalRealization
public import ANNSUedaBridge.SurfaceSections
public import ANNSUedaBridge.DiscCofinality

/-! # ANNS IV.3.2 and IV.3.7, degree zero. From a twisted section to a global germ along the zero section -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic GlobalSections
open scoped Manifold ContDiff
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] (e : SurfaceMatch P.total)

def includeTerm (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (n : ℕ) :
    Global P u p n →ₗ[ℂ] Along (center V) where
  toFun v := ofOpen (D:=⊤) (fun _ _ => trivial) (monomial P u p v)
    fun y _ => ((e _ y).mp (monomial_good P u h p v y)).contMDiffWithinAt
  map_add' v w := by
    apply GlobalSections.ext
    intro y
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards with z
    change monomial P u p (v+w) z = monomial P u p v z + monomial P u p w z
    rw [monomial,monomial,monomial,value_add _ _ _ _ _ (index_mem P z.proj),add_mul]
  map_smul' c v := by
    apply GlobalSections.ext
    intro y
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards with z
    change monomial P u p (c • v) z = c * monomial P u p v z
    rw [monomial,monomial,value_smul _ _ _ _ _ (index_mem P z.proj),mul_assoc]

theorem include_at (v : Global P u p n) (y : center V) :
    (GlobalSections.atPoint y (includeTerm P u p h e n v)).val = ↑(monomial P u p v) := rfl

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
