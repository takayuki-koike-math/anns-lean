module

public import ANNS.ChapterIII.FatPointIdeal
public import ANNS.ChapterIII.PanelOverlap
public import ANNS.ChapterIII.PanelTransforms

/-! # ANNS III.2.74. The four substitutions hold for pullbacks of global sections on the actual blow-ups. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace FatPoint

open PlaneCusp Panel PlanePair Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Crossings
open ANNS.ChapterIII.VanishingOrder
open scoped ENat nonZeroDivisors

attribute [local instance] Center.separated Center.countable

abbrev P : Panel Node.A := standard
abbrev Q := P.second
abbrev π := Q.down ≫ P.down
abbrev I₁ := extendIdeal P.down I
abbrev I₂ := extendIdeal π I
abbrev J₁ := extendIdeal P.down J

theorem first_center : P.down.val.base Q.origin = PlaneCusp.origin := (P.second_exc 0).mpr rfl

theorem stages : Steps π {PlaneCusp.origin} 2 :=
  (P.step (Z := {PlaneCusp.origin}) rfl).comp (Q.step first_center)

theorem modification : Over π {PlaneCusp.origin} :=
  stages.over P.modification.analytic P.modification.downstairs

theorem substitution (φ : plane ⟶ plane) (i : Fin 2) {s : Panel.Sec Node.A}
    (h : ∀ w : H 2, (φ.val.base w : H 2) i = Panel.value Node.A w s) :
    LocalCoordinates.pull φ (axisFunction i) = s := by
  apply value_ext (M := Node.A)
  intro w
  rw [Panel.pull_value (N := Node.A) (M := Node.A),axis_value]
  exact h w

theorem uv : LocalCoordinates.pull (P.first.incl ≫ P.down) x₀ = x₀ ∧
    LocalCoordinates.pull (P.first.incl ≫ P.down) y₀ = x₀ * y₀ := by
  constructor
  · apply substitution _ 0
    intro w
    rw [axis_value]
    exact congrFun (P.first_map w) 0
  apply substitution _ 1
  intro w
  rw [map_mul,axis_value,axis_value]
  exact congrFun (P.first_map w) 1

theorem st : LocalCoordinates.pull (Q.incl ≫ P.down) x₀ = x₀ * y₀ ∧
    LocalCoordinates.pull (Q.incl ≫ P.down) y₀ = y₀ := by
  constructor
  · apply substitution _ 0
    intro w
    rw [map_mul,axis_value,axis_value]
    exact congrFun (P.second_map w) 0
  apply substitution _ 1
  intro w
  rw [axis_value]
  exact congrFun (P.second_map w) 1

theorem ab : LocalCoordinates.pull (Q.first.incl ≫ π) x₀ = x₀ ^ 2 * y₀ ∧
    LocalCoordinates.pull (Q.first.incl ≫ π) y₀ = x₀ * y₀ := by
  have e (w : H 2) : (Q.first.incl ≫ π).val.base w = P.loc (sndMap (fstMap w)) :=
    (congrArg P.center.proj (Q.first_map w)).trans (P.second_map _)
  constructor
  · apply substitution _ 0
    intro w
    rw [e,map_mul,map_pow,axis_value,axis_value]
    change w 0 * (w 0 * w 1) = w 0 ^ 2 * w 1
    rw [pow_two,mul_assoc]
  apply substitution _ 1
  intro w
  rw [map_mul,axis_value,axis_value]
  exact congrFun (e w) 1

theorem cd : LocalCoordinates.pull (Q.second.incl ≫ π) x₀ = x₀ * y₀ ^ 2 ∧
    LocalCoordinates.pull (Q.second.incl ≫ π) y₀ = y₀ := by
  have e (w : H 2) : (Q.second.incl ≫ π).val.base w = P.loc (sndMap (sndMap w)) :=
    (congrArg P.center.proj (Q.second_map w)).trans (P.second_map _)
  constructor
  · apply substitution _ 0
    intro w
    rw [e,map_mul,map_pow,axis_value,axis_value]
    change w 0 * w 1 * w 1 = w 0 * w 1 ^ 2
    rw [pow_two,mul_assoc]
  apply substitution _ 1
  intro w
  rw [axis_value]
  exact congrFun (e w) 1

end FatPoint

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
