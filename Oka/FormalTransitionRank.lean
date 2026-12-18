module

public import Oka.FormalObstructionMap
public import Oka.TransitionDimension
public import Oka.FibreBaseDimension

/-! Exact rank of every restriction and of the classes extendable to all orders, in a regular family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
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
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (h : Regular u M z)


abbrev stableDim (n : ℕ) := Module.finrank ℂ ↥(extendable u M z q c p n)

abbrev transitionRank (k n : ℕ) := Module.finrank ℂ ↥(restrictions u M z q c p k n).range

variable (hc : (D.map ⊤).comp c = b.scalars)

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include a hp hc hf hM in
theorem finite_level (n : ℕ) : FiniteDimensional ℂ ↥(level u M z q c p n) :=
  OnFibre.finite u M _ q a b (hp.power n) c hc hf hM

include a hp h hf hM

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include hc in
theorem transition_rank (k n : ℕ) :
    transitionRank u M z q c p k n + torsionDim D c (Parameter.image u M (q+1)) p (z^k) =
      reductionDim D c (Parameter.image u M q) p (z^n) +
        torsionDim D c (Parameter.image u M (q+1)) p (z^(k+n)) := by
  have hn := finite_level u M z q c p a hp b hf hM hc n
  have ht := (stalk_finite u M _ q a b (hp.power (k+n)) c
    (regular_power u M z h _) hc hf hM).2
  exact ShortLinear.transition_dimension (exact_level u M z q c p a hp h n)
    ((range_le u M z q c p a hp n).trans (extendable_le u M z q c p k n))
    (exact_level u M z q c p a hp h (k+n)).onto
    (obstruction_natural u M z q c p a hp h k n)
    (raise_inj D c _ p z k n) (killed_exact D c _ p z k n)

include b in
theorem stable_dimension (n : ℕ) :
    stableDim u M z q c p n = reductionDim D c (Parameter.image u M q) p (z^n) := by
  rw [stableDim,extendable_eq u M z q c p a hp b hf hM]
  exact LinearMap.finrank_range_of_inj (exact_level u M z q c p a hp h n).inj

end Oka.Grauert.FormalFibre
