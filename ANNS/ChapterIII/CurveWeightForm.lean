module

public import ANNS.ChapterIII.CurveReframe

/-! # ANNS v1.2 p.516. Turning the local weight formula into an equality of Chern forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation.Hodge
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open Plurisubharmonic.PotentialCurrent

/-- A single matching frame for the second metric suffices near each point.
In the common base coordinate the formula follows by differentiating twice. -/
theorem chern_of_weights (h : K.data.Metric) (g : L.data.Metric) (s : ℝ)
    (e : ∀ (a : L.data.Display) (y : X), y ∈ a.base →
      ∃ c : K.data.Display, y ∈ c.base ∧ h.weight c =ᶠ[𝓝 y] s • g.weight a) :
    h.chernReal ⊤ = s • reframe L K (g.chernReal ⊤) := by
  apply reframe_eq K L
  apply real_ext
  intro a y ha _
  obtain ⟨c,hc,he⟩ := e a y ha
  have hd := aligned_mem a c ha hc
  rw [at_smul (X:=TopCat.of X),reframe_at _ a c ha hc,chern_at K _ _ hd,chern_at L _ a ha]
  let f := g.weight a ∘ a.e.symm
  have hs : ContDiffAt ℝ 2 f (a.e y) :=
    ((g.smooth_weight a).contDiffAt (a.domain.isOpen.mem_nhds (a.to_domain ha))).of_le (by simp)
  have hw : ∀ᶠ w in 𝓝 (a.e y), h.weight (aligned a c) (a.e.symm w) = (s • f) w := by
    filter_upwards [(a.e.tendsto_symm (a.source ha)).eventually he] with w hw
    exact hw
  have hg := RootForms.curvature_matrix L g a ha f (Eventually.of_forall fun _ ↦ rfl)
  have hk : h.iCurvature (aligned a c) y = s • g.iCurvature a y := by
    refine (RootForms.curvature_matrix K h _ hd (s • f) hw).trans ?_
    change ppForm OneOne.singleRow (Strict.matrix (s • f) (a.e y)) = s • g.iCurvature a y
    rw [hg,matrix_smul hs,pp_smul]
  rw [hk,smul_comm]

theorem transported_chern (u : L.data.Iso K.data) (g : L.data.Metric) :
    (transportedMetric u g).chernReal ⊤ = reframe L K (g.chernReal ⊤) := by
  have e : ∀ (a : L.data.Display) (y : X), y ∈ a.base →
      ∃ c : K.data.Display, y ∈ c.base ∧
        (transportedMetric u g).weight c =ᶠ[𝓝 y] (1:ℝ) • g.weight a := by
    intro a y ha
    refine ⟨send u a,ha,?_⟩
    rw [one_smul]
    filter_upwards [a.base.isOpen.eventually_mem ha] with z hz
    exact transported_weight u g a hz
  exact (chern_of_weights K L _ _ 1 e).trans (one_smul ℝ _)

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
