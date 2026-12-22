module

public import ANNS.ChapterIII.CuspStrictTrace
public import ANNS.ChapterIII.AxisStrictTrace

/-! # ANNS III.2.73. The incidence equations of all four curves on the last two charts. -/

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

abbrev E₁₂ := A₁.lift A₀.exc

theorem e₁₂ (z : H 2) :
    A₁.first.loc z ∉ E₁₂.val ∧ (A₂.loc z ∈ E₁₂.val ↔ z 0 = 0) :=
  A₁.lift_x (P := A₀.exc) A₀.first_exc z

theorem first_chart (z : H 2) :
    A₂.first.loc z ∉ E₁.val ∧
    (A₂.first.loc z ∈ E₂.val ↔ z 1 = 0) ∧
    (A₂.first.loc z ∈ C₃.val ↔ z 1 = 1) ∧
    (A₂.first.loc z ∈ E₃.val ↔ z 0 = 0) :=
  ⟨(A₂.lift_x (P := E₁₂) (fun w ↦ (e₁₂ w).2) z).1,
    (A₂.lift_y (P := A₁.exc) A₁.second_exc z).1,
    (A₂.lift_diagonal (P := C₂) c₂_ab z).1,A₂.first_exc z⟩

theorem second_chart (z : H 2) :
    A₂.second.loc z ∉ E₂.val ∧
    (A₂.second.loc z ∈ E₁.val ↔ z 0 = 0) ∧
    (A₂.second.loc z ∈ C₃.val ↔ z 0 = 1) ∧
    (A₂.second.loc z ∈ E₃.val ↔ z 1 = 0) :=
  ⟨(A₂.lift_y (P := A₁.exc) A₁.second_exc z).2,
    (A₂.lift_x (P := E₁₂) (fun w ↦ (e₁₂ w).2) z).2,
    (A₂.lift_diagonal (P := C₂) c₂_ab z).2,A₂.second_exc z⟩

theorem triple (z : H 2) :
    (A₂.loc z ∈ E₁₂.val ↔ z 0 = 0) ∧ (A₂.loc z ∈ A₁.exc.val ↔ z 1 = 0) ∧
      (A₂.loc z ∈ C₂.val ↔ z 1 = z 0) :=
  ⟨(e₁₂ z).2,A₁.second_exc z,c₂_ab z⟩

theorem tangency (z : H 2) :
    (A₁.loc z ∈ A₀.exc.val ↔ z 0 = 0) ∧ (A₁.loc z ∈ C₁.val ↔ z 1 ^ 2 = z 0) :=
  ⟨A₀.first_exc z,c₁_uv z⟩

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
