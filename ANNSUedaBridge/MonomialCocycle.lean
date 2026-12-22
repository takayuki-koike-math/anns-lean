module

public import ANNSUedaBridge.NonTorsionCompletion

/-! # ANNS IV.3.4. A single Fourier mode and its holomorphic primitive -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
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

variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

namespace Monomial
open Overlap

def piece {I : Type} (A : Opens ℂ) (F : I → I → X → ℂ → ℂ) (n : ℕ)
    (i j : I) (x : X) (w : ℂ) := coefficients A F n i j x * w^n

theorem hol (c : Overlap.Cocycle B (adjust a u) A F) (r : Radial A) (n : ℕ) :
    Overlap.Cocycle B (adjust a u) A (piece A F n) where
  hol i j :=
    (ProductHol.of_base (B:=B) (W:=P.U i ⊓ P.U j) A
      (f:=coefficients A F n i j) (fun y hy => c.hol.hol r n i j y hy.1 hy.2)).mul
      (ProductHol.of_fiber B _ (g:=fun w => w^n) (fun _ _ => analyticAt_id.pow n))
  eqn i j k x hi hj hk w _ := by
    have e := c.signed r n i j k x hi hj hk
    rw [← inv_power,zpow_natCast] at e
    unfold piece
    rw [mul_pow]
    linear_combination w^n * e

theorem solves (n : ℕ) (e : SolvableAt B (adjust a u) n (coefficients A F n)) :
    Overlap.Exact B (adjust a u) A (piece A F n) := by
  obtain ⟨b,hb,t⟩ := e
  refine ⟨fun i x w => b i x * w^n,fun i =>
    (ProductHol.of_base (B:=B) (W:=P.U i) A (f:=b i) (hb i)).mul
      (ProductHol.of_fiber B _ (g:=fun w => w^n) (fun _ _ => analyticAt_id.pow n)),?_⟩
  intro i j x hi hj w _
  have e := t i j x hi hj
  rw [← inv_power,zpow_natCast] at e
  change b j x * (_ * w)^n - b i x * w^n = coefficients A F n i j x * w^n
  rw [mul_pow]
  linear_combination w^n * e

end Monomial
end LinearTube
end
end ANNS.ChapterIV.JetTopology
