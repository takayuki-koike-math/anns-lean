module

public import ANNS.ChapterIII.CenterChart
public import ANNS.ChapterIII.PatchingRegular

/-! # ANNS III.2.15. The point set of the blow-up and its chart away from the fiber. -/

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

variable {X Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {p : X}

abbrev Direction (n : ℕ) := ℙ ℂ (H (n+1))

abbrev basis (n : ℕ) := ContinuousLinearEquiv.refl ℂ (H (n+1))

abbrev Model (n : ℕ) := Tautological.Total (basis n)

abbrev modelAtlas (n : ℕ) := Tautological.structureAtlas (basis n)

/-- The underlying points are specified before any topology is chosen. -/
inductive Points {X : Type} (p : X) (n : ℕ) where
  | outside (x : X) (h : x ≠ p)
  | above (l : Direction n)

def base : Points p n → X
  | .outside x _ => x
  | .above _ => p

def place (p x : X) (l : Direction n) : Points p n :=
  if h : x = p then .above l else .outside x h

theorem base_place (x : X) (l : Direction n) : base (place p x l) = x := by
  by_cases h : x = p <;> simp [place,h,base]

theorem above_inj : Function.Injective (Points.above (p := p) (n := n)) := by
  intro v w h
  cases h
  rfl

theorem fiber (z : Points p n) (hz : base z = p) : ∃ l, z = .above l := by
  cases z with
  | outside x hx => exact (hx hz).elim
  | above l => exact ⟨l,rfl⟩

theorem away_inj {z w : Points p n} (h : base z ≠ p) (he : base z = base w) :
    z = w := by
  cases z with
  | above l => exact (h rfl).elim
  | outside x hx =>
    cases w with
    | above l => exact (h he).elim
    | outside y hy =>
      change x = y at he
      subst y
      rfl

def reference (n : ℕ) : Direction n :=
  ProjectiveAtlas.point (ProjectiveAtlas.pivot 0) 0

def away (p : X) (n : ℕ) : PartialEquiv (Points p n) X where
  toFun := base
  invFun x := place p x (reference n)
  source := base ⁻¹' {p}ᶜ
  target := {p}ᶜ
  map_source' _ h := h
  map_target' x h := by
    change base (place p x _) ≠ p
    rwa [base_place]
  left_inv' z h := Eq.symm (away_inj h (base_place _ _).symm)
  right_inv' x _ := base_place _ _

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
