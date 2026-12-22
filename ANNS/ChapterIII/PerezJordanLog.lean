module
public import ANNS.ChapterI.PolynomialWinding
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Normed.Module.Connected

/-! # ANNS III.3.19. A logarithmic relation on a Jordan curve -/

@[expose] public section
noncomputable section

open Function Filter Set Metric Complex
open scoped Topology
open ANNS.RootContinuity.Rouche

namespace ANNS.ChapterIII.Dynamics.Perez.Jordan

/-- A nonvanishing continuous function on a simply connected domain admits a log. -/
theorem log_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (a : X) {f : X → ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ x, exp (g x) = f x := by
  obtain ⟨g, ⟨_, hg⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(X, ℂ)) (a₀ := a) (exp_log (hn a)) (fun x => hn x)
  exact ⟨g, g.continuous, fun x => congrFun hg x⟩

abbrev T := AddCircle (1 : ℝ)

variable {γ : T → ℂ} {x y : ℂ}

/-- Increment of a logarithm along a parametrized circle. -/
theorem increment (hc : Continuous γ) (hx : x ∉ range γ) :
    ∃ (u : ℝ → ℂ) (m : ℤ), Continuous u ∧
      (∀ t : ℝ, exp (u t) = γ (t : T) - x) ∧
      (∀ t, u (t+1) = u t + m * period) := by
  have hn (t : ℝ) : γ (t : T) - x ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨_,h⟩)
  obtain ⟨u,hu,he⟩ := log_lift 0 (f := fun t : ℝ => γ (t : T) - x)
    ((hc.comp (by fun_prop)).sub continuous_const) hn
  have h (t : ℝ) : exp (u (t+1) - u t) = 1 := by
    rw [exp_sub, he, he, AddCircle.coe_add_period, div_self (hn t)]
  obtain ⟨m,hm⟩ := exp_eq_one_iff.mp (h 0)
  refine ⟨u,m,hu,he,fun t => ?_⟩
  have hs := constant_logarithm (f := fun t => u (t+1) - u t) (by fun_prop) h t 0
  exact sub_eq_iff_eq_add'.mp (hs.trans hm)

/-- A periodic logarithm extends off the curve by Tietze. -/
theorem extend_log (hc : Continuous γ) (hi : Injective γ)
    {f : ℂ → ℂ} {u : ℝ → ℂ} (hu : Continuous u) (hp : Periodic u 1)
    (he : ∀ t : ℝ, exp (u t) = f (γ (t : T))) :
    ∃ H : ℂ → ℂ, Continuous H ∧ ∀ z ∈ range γ, exp (H z) = f z := by
  have hl : Continuous hp.lift := by
    apply continuous_quot_lift
    exact hu
  obtain ⟨H,hH⟩ := ContinuousMap.exists_extension (hc.isClosedEmbedding hi)
    (⟨hp.lift,hl⟩ : C(T, ℂ))
  refine ⟨H, H.continuous, ?_⟩
  rintro _ ⟨a, rfl⟩
  have hh : H (γ a) = hp.lift a := congrArg (fun k : C(T,ℂ) => k a) hH
  rw [hh]
  induction a using QuotientAddGroup.induction_on
  exact he _

/-- The two circle indices are integrally dependent, so a nontrivial
monomial in the two coordinate differences has a logarithm on the curve. -/
theorem relation (hc : Continuous γ) (hi : Injective γ)
    (hx : x ∉ range γ) (hy : y ∉ range γ) :
    ∃ (a b : ℤ) (H : ℂ → ℂ), (a ≠ 0 ∨ b ≠ 0) ∧ Continuous H ∧
      ∀ z ∈ range γ, exp (H z) = (z-x)^a * (z-y)^b := by
  obtain ⟨u,m,hu,hx',hm⟩ := increment hc hx
  obtain ⟨v,n,hv,hy',hn⟩ := increment hc hy
  have h : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a*m + b*n = 0 := by
    by_cases h : m = 0
    · exact ⟨1,0,Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨-n,m,Or.inr h,by ring⟩
  obtain ⟨a,b,hne,he⟩ := h
  let w (t : ℝ) := a * u t + b * v t
  have hp : Periodic w 1 := by
    intro t
    unfold w
    rw [hm,hn]
    have hr : (a:ℂ)*m + (b:ℂ)*n = 0 := by exact_mod_cast he
    linear_combination period * hr
  have hw (t : ℝ) : exp (w t) = (γ (t : T)-x)^a * (γ (t : T)-y)^b := by
    unfold w
    rw [exp_add, exp_intCast_mul, exp_intCast_mul, hx',hy']
  obtain ⟨H,hH,ht⟩ := extend_log hc hi (f := fun z => (z-x)^a * (z-y)^b)
    (show Continuous w by unfold w; fun_prop) hp hw
  exact ⟨a,b,H,hne,hH,ht⟩

end ANNS.ChapterIII.Dynamics.Perez.Jordan
