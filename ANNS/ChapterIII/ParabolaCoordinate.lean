module

public import ANNS.ChapterIII.ParabolaChart

/-! # ANNS III.2.42. The second coordinate identifies the curve biholomorphically with the complex line -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace Square

open Metric

def point (w : ℂ) : curve := ⟨![sq w,w],rfl⟩

def coord : curve ≃ ℂ where
  toFun p := p.val 1
  invFun := point
  left_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact p.property
    rfl
  right_inv _ := rfl

def coordinate : smooth.atlas.Biholo line where
  e := coord
  hol p := by
    apply line_iff.mpr
    have h := (plain_iff.mpr (Oka.Grauert.Coordinate.analytic_coord 1 p.val))
    exact h.comp (smooth.inclusion p)
  inv := by
    apply (smooth.regular_iff point).mpr
    intro w
    apply regular_plain.mpr
    apply good_pi.mpr
    intro i
    apply line_good.mpr
    fin_cases i
    · exact analytic w
    exact analyticAt_id

def projection (p : curve) : ℂ := p.val 0

theorem projection_eq : projection = sq ∘ coordinate.e :=
  funext fun p ↦ p.property.symm

theorem regular_projection : smooth.atlas.Regular line projection := by
  rw [projection_eq]
  exact regular.comp coordinate.hol

end Square

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
