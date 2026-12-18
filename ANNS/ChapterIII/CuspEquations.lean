module

public import ANNS.ChapterIII.CuspCenters

/-! # ANNS III.2.73. All six chart equations, by pulling back the given global section on the actual blow-up. -/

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

variable (a : Panel M) [T2Space X]

theorem first_value (s : Panel.Sec M) (z : H 2) :
    Panel.value a.up (a.first.loc z) (a.pulled s) = Panel.value M (a.loc (fstMap z)) s :=
  (Panel.pull_value (N := a.up) (M := M) a.down _ _).trans
    (congrArg (fun p ↦ Panel.value M p s) (a.first_map z))

theorem second_value (s : Panel.Sec M) (z : H 2) :
    Panel.value a.up (a.second.loc z) (a.pulled s) = Panel.value M (a.loc (sndMap z)) s :=
  (Panel.pull_value (N := a.up) (M := M) a.down _ _).trans
    (congrArg (fun p ↦ Panel.value M p s) (a.second_map z))

theorem initial (z : H 2) :
    Panel.value Node.A (A₀.loc z) equation = z 1 ^ 2 - z 0 ^ 3 := by
  change Panel.value Node.A z (y₀ ^ 2 - x₀ ^ 3) = _
  rw [map_sub,map_pow,map_pow,axis_value,axis_value]

theorem uv (z : H 2) :
    Panel.value A₀.up (A₁.loc z) F₁ = z 0 ^ 2 * (z 1 ^ 2 - z 0) := by
  rw [first_value A₀ equation,initial]
  change (z 0 * z 1) ^ 2 - z 0 ^ 3 = _
  ring

theorem st (z : H 2) :
    Panel.value A₀.up (A₀.second.loc z) F₁ = z 1 ^ 2 * (1 - z 0 ^ 3 * z 1) := by
  rw [second_value A₀ equation,initial]
  change z 1 ^ 2 - (z 0 * z 1) ^ 3 = _
  ring

theorem ab (z : H 2) :
    Panel.value A₁.up (A₂.loc z) F₂ = z 0 ^ 2 * z 1 ^ 3 * (z 1 - z 0) := by
  rw [second_value A₁ F₁,uv]
  change (z 0 * z 1) ^ 2 * (z 1 ^ 2 - z 0 * z 1) = _
  ring

theorem cd (z : H 2) :
    Panel.value A₁.up (A₁.first.loc z) F₂ = z 0 ^ 3 * (z 0 * z 1 ^ 2 - 1) := by
  rw [first_value A₁ F₁,uv]
  change z 0 ^ 2 * ((z 0 * z 1) ^ 2 - z 0) = _
  ring

theorem rt (z : H 2) :
    Panel.value A₂.up (A₂.first.loc z) F₃ = z 0 ^ 6 * z 1 ^ 3 * (z 1 - 1) := by
  rw [first_value A₂ F₂,ab]
  change z 0 ^ 2 * (z 0 * z 1) ^ 3 * (z 0 * z 1 - z 0) = _
  ring

theorem alpha_beta (z : H 2) :
    Panel.value A₂.up (A₂.second.loc z) F₃ = z 0 ^ 2 * z 1 ^ 6 * (1 - z 0) := by
  rw [second_value A₂ F₂,ab]
  change (z 0 * z 1) ^ 2 * z 1 ^ 3 * (z 1 - z 0 * z 1) = _
  ring

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
