module

public import Oka.AnalyticChartSections

/-! Substitution in reduced function germs along a map analytic just at the given point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Coordinates
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}

variable {x : U} {y : V} {j : U → V}

theorem substitution (c : ContinuousAt j x) (e : j x = y)
    (h : ∀ f : V → ℂ, Hol B y f → Hol A x (f ∘ j)) :
    ∃! φ : baseStalk B y →+* baseStalk A x,
      ∀ (s : baseStalk B y) (f : V → ℂ), Rep B s f → Rep A (φ s) (f ∘ j) := by
  subst y
  choose g k using fun s : baseStalk B (j x) => represents s
  choose r w using fun s => of_hol (h _ (k s).hol)
  have l (s : baseStalk B (j x)) (f : V → ℂ) (q : Rep B s f) : Rep A (r s) (f ∘ j) :=
    (w s).congr (c.eventually ((k s).eq q))
  let θ : baseStalk B (j x) →+* baseStalk A x :=
    { toFun := r
      map_zero' := (l _ _ rep_zero).unique rep_zero
      map_one' := (l _ _ rep_one).unique rep_one
      map_add' := fun s t => (l _ _ ((k s).add (k t))).unique ((w s).add (w t))
      map_mul' := fun s t => (l _ _ ((k s).mul (k t))).unique ((w s).mul (w t)) }
  exact ⟨θ,l,fun _ p => RingHom.ext fun s => (p s _ (k s)).unique (w s)⟩
end Coordinates
end Oka.Grauert.AnalyticSpace
