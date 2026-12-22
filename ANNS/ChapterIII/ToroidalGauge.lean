module

public import ANNS.ChapterIII.ToroidalCycleClass

/-! # ANNS III.2.202. Changing holomorphic frames detects equality of line bundle classes -/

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


def vertex (w : Co B U 0) (i : I) : X → ℂ :=
  scalar (point B.units.obj U w i le_rfl)

theorem vertex_on (w : Co B U 0) (i : I) : On B (U i) (vertex w i) := scalar_on _

theorem vertex_val (w : Co B U 0) (i : I) (hi : W ≤ U i) (x : W) :
    atPt (point B.units.obj U w i hi) x = vertex w i x := by
  have e : point B.units.obj U w i hi =
      OrderedCech.res B.units.obj hi (point B.units.obj U w i le_rfl) := by
    unfold point OrderedCech.part
    rw [res_res]
  rw [e,at_res]
  exact (scalar_at _ ⟨x.val,hi x.property⟩).symm

theorem read_delta (w : Co B U 0) (a : Co B U 1) (i j : I)
    (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    atPt (edge B.units.obj U (d B.units U 0 w + a) i j hi hj) x * vertex w i x =
      vertex w j x * atPt (edge B.units.obj U a i j hi hj) x := by
  have e : edge B.units.obj U (d B.units U 0 w + a) i j hi hj + point B.units.obj U w i hi =
      point B.units.obj U w j hj + edge B.units.obj U a i j hi hj := by
    have l (b t : Co B U 1) : edge B.units.obj U (b+t) i j hi hj =
        edge B.units.obj U b i j hi hj + edge B.units.obj U t i j hi hj := by
      unfold edge OrderedCech.part
      exact map_add _ _ _
    rw [l,d,delta_zero]; abel
  have q := congrArg (fun v : UnitAt B W => atPt v x) e
  dsimp only at q
  rwa [at_add,at_add,vertex_val,vertex_val] at q

namespace Cycle
variable (C D : Cycle B U) (hu : iSup U = ⊤)

def Equivalent : Prop :=
  ∃ u : I → X → ℂ, (∀ i,On B (U i) (u i)) ∧
    ∀ i j x,x ∈ U i → x ∈ U j → C.t i j x * u i x = u j x * D.t i j x

theorem eq_of_equiv (h : C.Equivalent D) : C.bundle hu = D.bundle hu := by
  obtain ⟨u,hs,he⟩ := h
  let w := CechOne.vertices B.units U (fun i => make (hs i))
  have q (i : I) (x : X) (hx : x ∈ U i) : vertex w i x = u i x := by
    rw [← vertex_val w i le_rfl ⟨x,hx⟩]
    unfold w
    rw [CechOne.vertices_apply,at_res,at_make]
  apply (C.eq_iff hu D).mpr
  refine ⟨w,eq_sub_iff_add_eq.mpr ?_⟩
  apply CechOne.ext
  intro i j
  apply at_ext (B:=B) (W:=U i ⊓ U j)
  intro x
  apply mul_right_cancel₀ ((hs i).nz x x.property.1)
  rw [← q i x x.property.1,read_delta,C.read,D.read,q _ _ x.property.1,q _ _ x.property.2]
  exact (he i j x x.property.1 x.property.2).symm

theorem equiv_of_eq (h : C.bundle hu = D.bundle hu) : C.Equivalent D := by
  obtain ⟨w,hw⟩ := (C.eq_iff hu D).mp h
  refine ⟨vertex w,vertex_on w,fun i j x hi hj => ?_⟩
  have q := read_delta w D.form i j (show U i ⊓ U j ≤ _ from inf_le_left)
    inf_le_right ⟨x,hi,hj⟩
  rw [eq_sub_iff_add_eq.mp hw,C.read,D.read] at q
  exact q
end Cycle

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
