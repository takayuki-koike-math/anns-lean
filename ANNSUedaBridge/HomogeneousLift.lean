module

public import ANNSUedaBridge.TwistedPowers
public import ANNS.ChapterIII.FiberPullLinear

/-! # ANNS IV.3.7. Multiplying a twisted one-cocycle by the matching fiber monomial -/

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


namespace Powers
open PolynomialLift
local notation "S₀" => Line.baseSpace (B := B)

variable {n : ℕ}

def entries (z : rows P u p n) := PolynomialLift.read B (basis P u p n) z.val

def poly (z : rows P u p n) (i j : P.I) (x : X) (w : ℂ) :=
  entries P u p z i j x * w^n

theorem cycle (A : Opens ℂ) (z : rows P u p n) :
    Overlap.Cocycle B (adjust a u) A (poly P u p z) where
  hol i j :=
    (ProductHol.of_base (B:=B) (W:=P.U i ⊓ P.U j) A
      (f:=entries P u p z i j) (fun y hy => PolynomialLift.hol B (basis P u p n)
        z.val i j y hy.1 hy.2)).mul
      (ProductHol.of_fiber B _ (g:=fun w => w^n) (fun _ _ => analyticAt_id.pow n))
  eqn i j k x hi hj hk w _ := by
    have e : transition (Sharp.twist (adjust a u) n) i j x * entries P u p z j k x -
        entries P u p z i k x + entries P u p z i j x = 0 :=
      PolynomialLift.relation B _ (cover P) (basis_presents P u p n)
        z.val z.property i j k x hi hj hk
    rw [Sharp.twist,transition_power,← Overlap.inv_power,zpow_natCast] at e
    unfold poly
    rw [mul_pow]
    linear_combination w^n * e

variable {x₁ : Total V}

theorem evaluate (z : rows P u p n)
    (hi : x₁ ∈ patch P A i) (hj : x₁ ∈ patch P A j) :
    Scalar.entry P.total (complex P) (toCycle P u h r p (cycle P u p A z)) i j x₁ =
      entries P u p z i j x₁.proj * coord P u i x₁^n :=
  (Scalar.entry_eq P.total (complex P) _ hi hj).trans
    (read_write_one P u h r p (cycle P u p A z).hol i j ⟨x₁,hi,hj⟩)

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
