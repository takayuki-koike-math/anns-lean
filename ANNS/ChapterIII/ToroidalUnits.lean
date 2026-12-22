module

public import ANNS.ChapterIII.ToroidalAffinePicard

/-! # ANNS III.2.202. Pointwise nonzero sections, their values and multiplicative Čech cocycles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


abbrev UnitAt (B : Atlas X) (W : Opens X) := S B.units.obj W

structure On (B : Atlas X) (W : Opens X) (b : X → ℂ) : Prop where
  hol : ∀ x ∈ W,B.Good b x
  nz : ∀ x ∈ W,b x ≠ 0

def make {b : X → ℂ} (h : On B W b) : UnitAt B W :=
  (B.unitsEquiv W).symm (.ofMul ⟨B.ofGood W b h.hol,fun x => h.nz x x.property⟩)

abbrev atPt (q : UnitAt B W) (x : W) : ℂ := (B.unitsEquiv W q).toMul.val.val x

theorem at_make {b : X → ℂ} (h : On B W b) (x : W) : atPt (make h) x = b x := by
  unfold make atPt
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem at_nz (q : UnitAt B W) (x : W) : atPt q x ≠ 0 :=
  (B.unitsEquiv W q).toMul.property _

theorem at_add (q t : UnitAt B W) (x : W) :
    atPt (q+t) x = atPt q x * atPt t x := rfl

theorem at_res (h : D ≤ W) (q : UnitAt B W) (x : D) :
    atPt (OrderedCech.res B.units.obj h q) x = atPt q ⟨x,h x.property⟩ := rfl

def scalar (q : UnitAt B W) : X → ℂ := Atlas.extend (B.unitsEquiv W q).toMul.val

theorem scalar_at (q : UnitAt B W) (x : W) : scalar q x = atPt q x :=
  Atlas.extend_eq (B.unitsEquiv W q).toMul.val x

theorem at_ext {q t : UnitAt B W} (h : ∀ x : W,atPt q x = atPt t x) : q = t := by
  apply (B.unitsEquiv W).injective
  apply Additive.toMul.injective
  exact Subtype.ext (Subtype.ext (funext h))

theorem scalar_on (q : UnitAt B W) : On B W (scalar q) :=
  ⟨fun _ hx => Atlas.extend_good _ hx,fun x hx =>
    (scalar_at q ⟨x,hx⟩).symm ▸ at_nz q ⟨x,hx⟩⟩

/-- Numerical cocycle, using the orientation of the ordered Čech differential. -/
structure Cycle (B : Atlas X) (U : I → Opens X) where
  t : I → I → X → ℂ
  unit : ∀ i j, On B (U i ⊓ U j) (t i j)
  triple : ∀ i j k z,z ∈ U i → z ∈ U j → z ∈ U k → t j k z * t i j z = t i k z

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
