module

public import Oka.NormalizeGraphAnalytic

/-! Representing a function germ upstairs by a linear polynomial in the new variables. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- A holomorphic germ at a branch is the restriction of an ambient function
which may be chosen linear in the new coordinates. -/
theorem linear_rep (m : Param A Z u v w.base) (t : Frame A G w.base)
    (h : Hol (functions A) w b) :
    ∃ F : I → V → ℂ, (∀ i, AnalyticAt ℂ (F i) (u w.base)) ∧
      b =ᶠ[𝓝 w] fun z => ∑ i, F i (u z.base) * z.val (G i) := by
  obtain ⟨f,hf,r⟩ := hol_iff.mp h
  obtain ⟨a,ha,s⟩ := t.values hf
  choose F hF e using fun i => (m.represent _).mp (ha i)
  refine ⟨F,hF,?_⟩
  filter_upwards [r,((continuous_base A).tendsto w).eventually
    (s.and (eventually_all.mpr e))] with z hz he
  exact hz.trans ((he.1 z rfl).trans (Finset.sum_congr rfl fun i _ =>
    congrArg (· * z.val (G i)) (he.2 i)))

theorem ambient_rep (m : Param A Z u v w.base) (t : Frame A G w.base)
    (h : Hol (functions A) w b) :
    ∃ H : V × (I → ℂ) → ℂ, AnalyticAt ℂ H (coordinates u G w) ∧
      b =ᶠ[𝓝 w] H ∘ coordinates u G := by
  obtain ⟨F,hF,e⟩ := linear_rep m t h
  let H (i : I) (z : V × (I → ℂ)) := F i z.1 * z.2 i
  refine ⟨∑ i, H i, Finset.analyticAt_sum _ ?_, ?_⟩
  · exact fun i _ => ((hF i).comp_of_eq analyticAt_fst rfl).mul
      (((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd)
  · filter_upwards [e] with z hz
    rw [Function.comp_apply, Finset.sum_apply]
    exact hz
end Oka.Grauert.Normalize
