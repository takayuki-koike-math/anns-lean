module

public import Oka.TruncatedInjection
public import Oka.NaturalZeroth
public import Oka.TruncatedComparison

/-! Parameter action on the zeroth direct image of the truncated module factors as restriction followed by an injection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Truncation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)
open FormalFibre


variable (h : Regular u M z)

omit [T2Space X] [T1Space Y] in
include h in
theorem scale_rank (k n : ℕ) :
    Module.finrank ℂ ↥(scale D c (Parameter.image u (term u M z (k+n)) 0) p (z^k)).range =
      Module.finrank ℂ ↥(images u M z 0 c p k n).range := by
  let e := pull_factor u (pow_add z k n)
  have hm := multiply_mono T M e (regular_power u M z h k)
  have hi := Canonical.zeroth_mono _ u.σ (push_mono u _ hm)
  let j := ((direct u.σ).rightDerived 0).map (multiply T M e)
  have eq : scale D c (Parameter.image u (term u M z (k+n)) 0) p (z^k) =
      (morph c p j).comp (images u M z 0 c p k n) := by
    refine LinearMap.ext fun x => ?_
    rw [scale,← derived_times,LinearMap.comp_apply,images,← ComplexStalk.comp,
      transition]
    unfold j
    rw [← Functor.map_comp,factor]
  rw [eq]
  exact post_rank _ _ (ComplexStalk.injective c j p)

include a hp h

theorem scale_rank_fibre (k n : ℕ) :
    Module.finrank ℂ ↥(scale D c (Parameter.image u (term u M z (k+n)) 0) p (z^k)).range =
      transitionRank u M z 0 c p k n := by
  rw [scale_rank u M z c p h]
  exact (square_rank _ _ (atLevel u M z 0 c p a hp (k+n)).toLinearMap
    (atLevel u M z 0 c p a hp n).toLinearMap (atLevel u M z 0 c p a hp (k+n)).surjective
      (atLevel u M z 0 c p a hp n).injective (compatible_level u M z 0 c p a hp k n)).symm

end Oka.Grauert.Truncation
