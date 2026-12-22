module

public import ANNS.ChapterIII.ToroidalUnits

/-! # ANNS III.2.202. Realizing and reading multiplicative cocycles on an arbitrary atlas -/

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


abbrev Co (B : Atlas X) (U : I → Opens X) (q : ℕ) := Comparison.A B.units U q

def entry (a : Co B U 1) (i j : I) : UnitAt B (U i ⊓ U j) :=
  edge B.units.obj U a i j inf_le_left inf_le_right

theorem entry_res (a : Co B U 1) (i j : I) (hi : W ≤ U i) (hj : W ≤ U j) :
    edge B.units.obj U a i j hi hj =
      OrderedCech.res B.units.obj (le_inf hi hj) (entry a i j) := by
  unfold entry edge OrderedCech.part
  rw [res_res]

def Cycle.form (C : Cycle B U) : Co B U 1 :=
  CechOne.pairs B.units U fun i j => make (C.unit i j)

theorem Cycle.read (C : Cycle B U) (i j : I) (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    atPt (edge B.units.obj U C.form i j hi hj) x = C.t i j x := by
  unfold form
  rw [CechOne.pairs_apply,at_res,at_make]

theorem Cycle.closed (C : Cycle B U) : d B.units U 1 C.form = 0 := by
  apply (CechOne.closed_iff _).mpr
  intro i j k W hi hj hk
  rw [sub_add_eq_add_sub,sub_eq_zero]
  apply at_ext (B:=B) (W:=W)
  intro x
  rw [at_add,C.read,C.read,C.read]
  exact C.triple i j k x (hi x.property) (hj x.property) (hk x.property)

def ofCo (a : Co B U 1) (h : d B.units U 1 a = 0) : Cycle B U where
  t i j := scalar (entry a i j)
  unit i j := scalar_on _
  triple i j k x hi hj hk := by
    let W := (U i ⊓ U j) ⊓ U k
    let y : W := ⟨x,⟨hi,hj⟩,hk⟩
    have e := (CechOne.closed_iff a).mp h i j k W (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right
    rw [sub_add_eq_add_sub,sub_eq_zero] at e
    have l (m n : I) (hm : W ≤ U m) (hn : W ≤ U n) :
        atPt (edge B.units.obj U a m n hm hn) y = scalar (entry a m n) x := by
      rw [entry_res a,at_res]
      exact (scalar_at (entry a m n) ⟨x,hm y.property,hn y.property⟩).symm
    have eq := congrArg (fun t : UnitAt B W => atPt t y) e
    dsimp only at eq
    rw [at_add,l,l,l] at eq
    exact eq

theorem ofCo_form (a : Co B U 1) (h : d B.units U 1 a = 0) : (ofCo a h).form = a := by
  apply CechOne.ext
  intro i j
  apply at_ext (B:=B) (W:=U i ⊓ U j)
  intro x
  rw [Cycle.read]
  exact scalar_at (entry a i j) x

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
