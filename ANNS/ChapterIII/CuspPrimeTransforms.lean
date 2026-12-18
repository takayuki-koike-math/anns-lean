module

public import ANNS.ChapterIII.CuspOrders

/-! # ANNS III.2.73. The successive divisors with the proper transforms of the older components. -/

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

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

abbrev D₀ := single divisorC
abbrev C₁ := A₀.lift divisorC
abbrev C₂ := A₁.lift C₁
abbrev C₃ := A₂.lift C₂
abbrev E₁ := A₂.lift (A₁.lift A₀.exc)
abbrev E₂ := A₂.lift A₁.exc
abbrev E₃ := A₂.exc

abbrev D₁ := Principal.divisor A₀.smooth (liftUnit reg₁)
abbrev D₂ := Principal.divisor A₁.smooth (liftUnit reg₂)
abbrev D₃ := Principal.divisor A₂.smooth (liftUnit reg₃)

theorem first_total : A₀.totalMap D₀ = D₁ := by
  rw [D₀,← divisor_cusp]
  exact A₀.pulled_divisor regular_equation

theorem second_total : A₁.totalMap D₁ = D₂ := A₁.pulled_divisor reg₁
theorem third_total : A₂.totalMap D₂ = D₃ := A₂.pulled_divisor reg₂

theorem first_divisor : D₁ = single C₁ + (2 : ℤ) • single A₀.exc := by
  have h := A₀.formula regular_equation
  rw [A₀.pulled_divisor regular_equation,divisor_cusp,A₀.single_lift,coefficients.1] at h
  exact h

theorem second_divisor :
    D₂ = single C₂ + (2 : ℤ) • single (A₁.lift A₀.exc) + (3 : ℤ) • single A₁.exc := by
  have h := A₁.formula reg₁
  rw [A₁.pulled_divisor reg₁,tangent_order] at h
  change D₂ = A₁.strictMap D₁ + (3 : ℤ) • single A₁.exc at h
  rw [first_divisor,map_add,map_zsmul,A₁.single_lift,A₁.single_lift] at h
  exact h

theorem third_divisor :
    D₃ = single C₃ + (2 : ℤ) • single E₁ + (3 : ℤ) • single E₂ + (6 : ℤ) • single E₃ := by
  have h := A₂.formula reg₂
  rw [A₂.pulled_divisor reg₂,triple_order] at h
  change D₃ = A₂.strictMap D₂ + (6 : ℤ) • single A₂.exc at h
  rw [second_divisor,map_add,map_add,map_zsmul,map_zsmul,A₂.single_lift,
    A₂.single_lift,A₂.single_lift] at h
  exact h

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
