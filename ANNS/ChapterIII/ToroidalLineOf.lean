module

public import ANNS.ChapterIII.ToroidalLifts

/-! # ANNS III.2.202. From every holomorphic factor to an actual analytic line bundle class -/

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


variable {R : Windows a} {U : I → Opens (Space R θ)} {V : J → Opens (Space R θ)}

variable {C D : Cycle (structureAtlas R θ) U} {F G : Factor (periods a θ)}
variable {S : Frames C} {T : Frames D}


namespace Window
variable (i j : Window R θ) (F : Factor (periods a θ))

theorem mult_nz (x : E) : i.multiplier F x ≠ 0 := (F.hol _).2 _

def ratio (x : E) : ℂ := j.multiplier F x / i.multiplier F x

theorem ratio_inv : Invariant (i.image ⊓ j.image) (i.ratio j F) := by
  intro x hx k
  unfold ratio
  rw [mult_shift j F hx.2,mult_shift i F hx.1,mul_div_mul_left _ _ ((F.hol k).2 x)]

theorem ratio_unit : On (structureAtlas R θ) (i.image ⊓ j.image)
    (descended R θ (i.ratio j F)) :=
  (ratio_inv i j F).unit
    (fun x hx => (j.mult_hol F hx.2).div (i.mult_hol F hx.1) (i.mult_nz F x))
    (fun x _ => div_ne_zero (j.mult_nz F x) (i.mult_nz F x))

variable (R : Windows a)

def glue (F : Factor (periods a θ)) :
    Cycle (structureAtlas R θ) image where
  t i j := descended R θ (i.ratio j F)
  unit i j := ratio_unit i j F
  triple i j k z hi hj hk := by
    obtain ⟨x,rfl⟩ := proj_surj R θ z
    rw [(j.ratio_inv k F).value ⟨hj,hk⟩,(i.ratio_inv k F).value ⟨hi,hk⟩,
      (i.ratio_inv j F).value ⟨hi,hj⟩]
    unfold ratio
    exact div_mul_div_cancel₀ (j.mult_nz F x)

def lifts (F : Factor (periods a θ)) : Frames (glue R F) where
  t i := i.multiplier F
  hol i _ hx := i.mult_hol F hx
  nz i x _ := i.mult_nz F x
  change i j x hi hj := by
    change _ = descended R θ (i.ratio j F) (proj R θ x) * _
    rw [(i.ratio_inv j F).value ⟨hi,hj⟩,ratio,div_mul_cancel₀ _ (i.mult_nz F x)]

end Window

def lineOf (R : Windows a) (F : Factor (periods a θ)) : Lines R θ :=
  (Window.glue R F).bundle (Window.cover R θ)

theorem presentation (R : Windows a) (F : Factor (periods a θ)) : Presents F (lineOf R F) :=
  ⟨_,_,Window.cover R θ,_,Window.lifts R F,(fun k i _ hx => i.mult_shift F hx k),rfl⟩

theorem equal_iff (R : Windows a) (F G : Factor (periods a θ)) :
    lineOf R F = lineOf R G ↔ F.Cobordant G :=
  classify (presentation R F) (presentation R G)

theorem presents_iff {L : Lines R θ} : Presents F L ↔ L = lineOf R F := by
  refine ⟨fun h => (classify h (presentation R F)).mpr ((equal_iff R F F).mp rfl),?_⟩
  rintro rfl
  exact presentation R F

theorem surj (R : Windows a) (θ : ℝ) : Surjective (lineOf (θ:=θ) R) := by
  intro L
  obtain ⟨F,h⟩ := factor_exists L
  exact ⟨F,(presents_iff.mp h).symm⟩

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
