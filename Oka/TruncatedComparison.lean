module

public import Oka.IteratedQuotient
public import Oka.TruncatedRank
public import Oka.FormalFibreNilpotent
public import Oka.FormalTransitionRank

/-! The rank of the base-change map for a truncated module equals the rank of the old restriction. -/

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


abbrev term (r : ℕ) := fibre u M (z^r)

abbrev higher (r : ℕ) := G c (Parameter.image u (term u M z r) q) p

def derivedSecond (k n : ℕ) :
    higher u (term u M z (k+n)) z q c p n ≃ₗ[ℂ] higher u M z q c p n :=
  let i := ((direct u.σ).rightDerived q).map
    (secondQuotient T M (pull_factor u (pow_add z k n)))
  LinearEquiv.ofBijective (morph c p i)
    ⟨ComplexStalk.injective c i p,ComplexStalk.onto c p i⟩

omit [T2Space X] [T1Space Y] in
theorem derivedSecond_apply (k n : ℕ) (x : higher u M z q c p (k+n)) :
    derivedSecond u M z q c p k n
      (morph c p (res u (term u M z (k+n)) (z^n) q) x) = images u M z q c p k n x := by
  change morph c p (((direct u.σ).rightDerived q).map
    (secondQuotient T M (pull_factor u (pow_add z k n)))) _ = _
  rw [← ComplexStalk.comp,res,← Functor.map_comp,proj,π_second]
  rfl

def simplifyLevel (k n : ℕ) :
    ↥(level u (term u M z (k+n)) z q c p n) ≃ₗ[ℂ] ↥(level u M z q c p n) :=
  ((atLevel u _ z q c p a hp n).symm.trans (derivedSecond u M z q c p k n)).trans
    (atLevel u M z q c p a hp n)

theorem simplifyLevel_apply (k n : ℕ) (x : higher u M z q c p (k+n)) :
    restrictions u M z q c p k n (atLevel u M z q c p a hp (k+n) x) =
      simplifyLevel u M z q c p a hp k n
        (fromStalk u (term u M z (k+n)) z q c p a hp n x) := by
  rw [compatible_level,simplifyLevel,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    fromStalk,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    derivedSecond_apply]

theorem change_rank (k n : ℕ) :
    Module.finrank ℂ ↥(change u (term u M z (k+n)) z q c p a hp n).range =
      transitionRank u M z q c p k n := by
  rw [← fromStalk_range]
  exact (square_rank _ _ (atLevel u M z q c p a hp (k+n)).toLinearMap
    (simplifyLevel u M z q c p a hp k n).toLinearMap (atLevel u M z q c p a hp (k+n)).surjective
      (simplifyLevel u M z q c p a hp k n).injective
        (simplifyLevel_apply u M z q c p a hp k n)).symm

end Oka.Grauert.Truncation
