module

public import Oka.TruncatedAction
public import Oka.TruncatedSequence

/-! Equal source and target dimensions in degree zero for the comparison after truncating a regular family. -/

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
theorem scale_nullity (k n : ℕ) [FiniteDimensional ℂ (higher u M z 0 c p (k+n))] :
    reductionDim D c (Parameter.image u (term u M z (k+n)) 0) p (z^k) =
      Module.finrank ℂ (higher u M z 0 c p k) := by
  have e : pull u.σ ⊤ (z^(k+n)) = pull u.σ ⊤ (z^n) * pull u.σ ⊤ (z^k) :=
    pull_factor u (by rw [Nat.add_comm,pow_add])
  let d := pull_factor u (pow_add z k n)
  let L := longExact (direct u.σ) (window_short T M e d (regular_power u M z h n))
  let F := (direct u.σ).rightDerived 0
  let j := F.map (multiply T M e)
  have hm := multiply_mono T M e (regular_power u M z h n)
  have : Mono j := Canonical.zeroth_mono _ u.σ (push_mono u _ hm)
  have hx : Function.Exact (morph c p j) (images u M z 0 c p k n) :=
    ComplexStalk.exact c p (L.middle 0).exact
  have a := (images u M z 0 c p k n).finrank_range_add_finrank_ker
  rw [hx.linearMap_ker_eq,LinearMap.finrank_range_of_inj (ComplexStalk.injective c j p),
    ← scale_rank u M z c p h,add_comm] at a
  exact Nat.add_right_cancel ((Submodule.finrank_quotient_add_finrank _).trans a.symm)

include a hp h

theorem equal_dimensions (k n : ℕ) [FiniteDimensional ℂ (higher u M z 0 c p (k+n))] :
    reductionDim D c (Parameter.image u (term u M z (k+n)) 0) p (z^n) =
      Module.finrank ℂ ↥(level u (term u M z (k+n)) z 0 c p n) := by
  refine Eq.trans ?_ (simplifyLevel u M z 0 c p a hp k n).finrank_eq.symm
  refine Eq.trans ?_ (atLevel u M z 0 c p a hp n).finrank_eq
  rw [Nat.add_comm k n]
  have hf : FiniteDimensional ℂ (higher u M z 0 c p (n+k)) := by
    rw [Nat.add_comm]; infer_instance
  exact scale_nullity u M z c p h n k

end Oka.Grauert.Truncation
