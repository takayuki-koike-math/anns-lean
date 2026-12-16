module

public import Oka.AdicFiniteSupport
public import Oka.SupportRank

/-! Finite fibres on proper supports. Degree one for relative ideals of finite sets detects finiteness, and every infinitesimal base change is then exact. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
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
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hp : Only D l p) (hz : Vanishes D l p)


open SupportedFibres

include a b hf hp hz

include c in
theorem zero_of_finite (h : (moduleSupport M ∩ Fiber f p).Finite) :
    AtMost u 0 p (moduleSupport M) := by
  apply (dimension_iff u M 0 c p l a b hf hp hz 0).mpr
  intro i hi N hZ _
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ hi)
  | succ j => exact finite_levels u a c l hp (h.subset (fun _ hx => ⟨hZ hx.1,hx.2⟩)) j 1

theorem finite_change (hM : Coherent R M) (h : (moduleSupport M ∩ Fiber f p).Finite) (n : ℕ) :
    Function.Bijective (change u M q c p l a hp n) :=
  top_change u q c p a l hp
    (AtMost.upper u 0 p (zero_of_finite u M c p l a b hf hp hz h) (Nat.zero_le _))
    (Subset.refl _) hM n

variable (hM : Coherent R M)
include hM c

theorem finite_iff_relative : (moduleSupport M ∩ Fiber f p).Finite ↔
    ∀ (E : Set X) (h : E ⊆ moduleSupport M), E ⊆ Fiber f p → E.Finite →
      p ∉ moduleSupport (Parameter.image u (relativeIdeal T h) 1) := by
  refine ⟨?_,finite_of_off u a b hf hM⟩
  intro h E he _ hE
  exact zero_of_finite u M c p l a b hf hp hz h 1 Nat.one_pos _
    (relative_support T he (support_closed M))
    (relative_coherent T a he (support_analytic_thickening T a hM) hE)

theorem finite_iff_upper : (moduleSupport M ∩ Fiber f p).Finite ↔
    Upper u 0 p (moduleSupport M) := by
  refine ⟨fun h => AtMost.upper u 0 p (zero_of_finite u M c p l a b hf hp hz h) le_rfl,?_⟩
  intro he
  apply (finite_iff_relative u M c p l a b hf hp hz hM).mpr
  intro E h _ hE
  exact he _ (relative_support T h (support_closed M))
    (relative_coherent T a h (support_analytic_thickening T a hM) hE)

theorem finite_iff_dimension_zero : (moduleSupport M ∩ Fiber f p).Finite ↔
    AtMost u 0 p (moduleSupport M) :=
  ⟨zero_of_finite u M c p l a b hf hp hz,
    fun h => (finite_iff_upper u M c p l a b hf hp hz hM).mpr (AtMost.upper u 0 p h le_rfl)⟩

theorem finite_iff_level (n : ℕ) : (moduleSupport M ∩ Fiber f p).Finite ↔
    LevelAtMost u 0 c p l (n+1) (moduleSupport M) :=
  (finite_iff_dimension_zero u M c p l a b hf hp hz hM).trans
    (dimension_iff u M 0 c p l a b hf hp hz n)
end Oka.Grauert.Adic
