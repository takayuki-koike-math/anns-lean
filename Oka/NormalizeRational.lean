module

public import Oka.NormalizeExcise

/-! The closure of a finite tuple of local meromorphic quotients is analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {a : V} {d : V → ℂ} {I : Type} [Fintype I]

/-- The graph of a tuple of quotients, written without division. -/
def rationalGraph (Z : Set V) (d : V → ℂ) (F : I → V → ℂ) : Set (V × (I → ℂ)) :=
  {z | (z.1 ∈ Z ∧ ∀ i, F i z.1 = d z.1 * z.2 i) ∧ d z.1 ≠ 0}

theorem analytic_cylinder (h : AnalyticSetAt Z a) (b : W) :
    AnalyticSetAt {z : V × W | z.1 ∈ Z} (a,b) := by
  obtain ⟨n,g,hg,e⟩ := h
  exact ⟨n,fun i => g i ∘ Prod.fst,fun i => (hg i).comp_of_eq analyticAt_fst rfl,
    (continuous_fst.tendsto (a,b)).eventually e⟩

theorem analytic_rational_closure [FiniteDimensional ℂ V] (h : AnalyticSetAt Z a)
    (hd : AnalyticAt ℂ d a) {F : I → V → ℂ} (t : ∀ i, AnalyticAt ℂ (F i) a) (b : I → ℂ) :
    AnalyticSetAt (closure (rationalGraph Z d F)) (a,b) := by
  have g : AnalyticAt ℂ (d ∘ Prod.fst) (a,b) := hd.comp_of_eq analyticAt_fst rfl
  let E (i : I) (z : V × (I → ℂ)) := F i z.1 - d z.1 * z.2 i
  have r (i : I) : AnalyticAt ℂ (E i) (a,b) :=
    ((t i).comp_of_eq (analyticAt_fst (p := (a,b))) rfl).sub (g.mul
      (((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt b).comp_of_eq analyticAt_snd rfl))
  have e := (analytic_cylinder h b).cuts E r
  unfold E at e
  simp only [sub_eq_zero] at e
  exact analytic_excise e g
end Oka.Grauert.Normalize
