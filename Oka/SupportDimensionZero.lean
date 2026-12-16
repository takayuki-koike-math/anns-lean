module

public import Oka.SupportGermVanishing
public import Oka.AdicFiniteCriterion

/-! Cohomological dimension zero on the support, with no scalar choices or global equations on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres Adic Parameter
variable (M) (p : Y)

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M)


include a b hf

theorem vanishing (h : (moduleSupport M ∩ Fiber f p).Finite) :
    AtMost u 0 p (moduleSupport M) := by
  intro i hi N hZ hN
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ hi)
  | succ q =>
    have hNf := hf.mono hZ
    have hfin : (moduleSupport N ∩ Fiber f p).Finite :=
      h.subset (fun _ hx => ⟨hZ hx.1,hx.2⟩)
    exact Relative.supported_vanishes u.σ hNf hfin q (grauert_on_support u a b hNf hN (q+1)).1

variable (hM : Coherent R M)
include hM

theorem relative_criterion : (moduleSupport M ∩ Fiber f p).Finite ↔
    ∀ (E : Set X) (h : E ⊆ moduleSupport M), E ⊆ Fiber f p → E.Finite →
      p ∉ moduleSupport (Parameter.image u (relativeIdeal T h) 1) := by
  refine ⟨?_,finite_of_off u a b hf hM⟩
  intro h E he _ hE
  exact vanishing u M p a b hf h 1 Nat.one_pos _
    (relative_support T he (support_closed M))
    (relative_coherent T a he (support_analytic_thickening T a hM) hE)

theorem degree_one : (moduleSupport M ∩ Fiber f p).Finite ↔
    Upper u 0 p (moduleSupport M) := by
  refine ⟨fun h => AtMost.upper u 0 p (vanishing u M p a b hf h) le_rfl,?_⟩
  intro he
  apply (relative_criterion u M p a b hf hM).mpr
  intro E h _ hE
  exact he _ (relative_support T h (support_closed M))
    (relative_coherent T a h (support_analytic_thickening T a hM) hE)

theorem dimension_zero : (moduleSupport M ∩ Fiber f p).Finite ↔
    AtMost u 0 p (moduleSupport M) :=
  ⟨vanishing u M p a b hf,
    fun h => (degree_one u M p a b hf hM).mpr (AtMost.upper u 0 p h le_rfl)⟩

end Oka.Grauert.SupportedFibres
