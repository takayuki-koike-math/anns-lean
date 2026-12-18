module

public import ANNS.ChapterIII.TriangularChart
public import ANNS.ChapterIII.SequenceOver

/-! # ANNS III.2.73. The three centers and the finite modification of the affine plane. -/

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

abbrev A₀ : Panel Node.A := standard
abbrev A₁ := A₀.first
abbrev A₂ := A₁.second

abbrev σ₁ := A₀.down
abbrev σ₂ := A₁.down
abbrev σ₃ := A₂.down

abbrev π₂ := σ₂ ≫ σ₁
abbrev π₃ := σ₃ ≫ π₂

theorem center₂ : σ₁.val.base A₁.origin = PlaneCusp.origin :=
  (A₀.first_exc 0).mpr rfl

theorem center₃ : σ₂.val.base A₂.origin = A₁.origin :=
  (A₁.second_exc 0).mpr rfl

theorem origin₃ : π₂.val.base A₂.origin = PlaneCusp.origin :=
  (congrArg σ₁.val.base center₃).trans center₂

theorem stages {Z : Set plane.space} (hz : PlaneCusp.origin ∈ Z) : Steps π₃ Z 3 := by
  have h₁ : A₁.origin ∈ σ₁.val.base ⁻¹' Z := by rw [mem_preimage,center₂]; exact hz
  have h₂ : A₂.origin ∈ π₂.val.base ⁻¹' Z := by rw [mem_preimage,origin₃]; exact hz
  exact ((A₀.step hz).comp (A₁.step h₁)).comp (A₂.step h₂)

theorem modification : Over π₃ {PlaneCusp.origin} :=
  (stages (Z := {PlaneCusp.origin}) rfl).over A₀.modification.analytic A₀.modification.downstairs

abbrev F₁ := A₀.pulled equation
abbrev F₂ := A₁.pulled F₁
abbrev F₃ := A₂.pulled F₂

theorem reg₁ : Regular A₀.up.object F₁ := A₀.pulled_regular regular_equation
theorem reg₂ : Regular A₁.up.object F₂ := A₁.pulled_regular reg₁
theorem reg₃ : Regular A₂.up.object F₃ := A₂.pulled_regular reg₂

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
