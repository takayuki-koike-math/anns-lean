module

public import Oka.AmbientJetFull

/-! Restriction and a first directional derivative along the zero section of a parametrized chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AmbientJet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm AnalyticChart RegularSequence
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {y : Y}
variable {Z : Set V} {u : Y → V} {v : V → Y} {I : Type} [Fintype I]

abbrev origin (I : Type) [Fintype I] (z : V) := (z,(0 : I → ℂ))

abbrev vertical (V : Type) [NormedAddCommGroup V] (i : I) : V × (I → ℂ) :=
  (0,Pi.single i 1)

abbrev along (F : V × (I → ℂ) → ℂ) : V → ℂ :=
  F ∘ origin I

def partialAlong (i : I) (F : V × (I → ℂ) → ℂ) (z : V) : ℂ :=
  fderiv ℂ F (origin I z) (vertical V i)

variable {F G : V × (I → ℂ) → ℂ} {p : V}

omit [FiniteDimensional ℂ V] in
theorem analytic_along (h : AnalyticAt ℂ F (origin I p)) : AnalyticAt ℂ (along F) p :=
  h.comp ((ContinuousLinearMap.inl ℂ V (I → ℂ)).analyticAt p)

omit [FiniteDimensional ℂ V] in
theorem analytic_partial (h : AnalyticAt ℂ F (origin I p)) (i : I) :
    AnalyticAt ℂ (partialAlong i F) p := by
  let ev : ((V × (I → ℂ)) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (vertical V i)
  apply analytic_along (F := ev ∘ fderiv ℂ F)
  exact (ev.analyticAt _).comp h.fderiv

variable (m : Param B Z u v y)

def applyOp (_m : Param B Z u v y)
    (D : (V × (I → ℂ) → ℂ) → V → ℂ)
    (r : base (origin I (u y))) : baseStalk B y :=
  value B y (D (has_rep r).choose ∘ u)

theorem applyOp_rep (D : (V × (I → ℂ) → ℂ) → V → ℂ)
    (hd : ∀ F G, F =ᶠ[𝓝 (origin I (u y))] G → D F =ᶠ[𝓝 (u y)] D G)
    (h : AnalyticAt ℂ F (origin I (u y))) (k : AnalyticAt ℂ (D F) (u y)) :
    Rep B (applyOp m D (germAt _ F)) (D F ∘ u) := by
  let r := germAt (origin I (u y)) F
  obtain ⟨l,w⟩ := (has_rep r).choose_spec
  have d := m.cont.eventually (hd _ _ (equal l h w))
  have e : D (has_rep r).choose ∘ u =ᶠ[𝓝 y] D F ∘ u := d
  exact (rep_value ((m.pull k).congr e.symm)).congr e

theorem along_rep (h : AnalyticAt ℂ F (origin I (u y))) :
    Rep B (applyOp m along (germAt _ F)) (along F ∘ u) := by
  apply applyOp_rep m along _ h (analytic_along h)
  intro f g e
  exact ((ContinuousLinearMap.inl ℂ V (I → ℂ)).continuous.tendsto (u y)).eventually e

theorem partial_rep (h : AnalyticAt ℂ F (origin I (u y))) (i : I) :
    Rep B (applyOp m (partialAlong i) (germAt _ F)) (partialAlong i F ∘ u) := by
  apply applyOp_rep m (partialAlong i) _ h (analytic_partial h i)
  intro f g e
  filter_upwards [((ContinuousLinearMap.inl ℂ V (I → ℂ)).continuous.tendsto (u y)).eventually
    e.eventually_nhds] with z hz
  exact congrArg (fun l : (V × (I → ℂ)) →L[ℂ] ℂ => l (vertical V i))
    (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hz)
end Oka.Grauert.AmbientJet
