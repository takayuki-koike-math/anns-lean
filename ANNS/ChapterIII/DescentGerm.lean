module

public import ANNS.ChapterIII.DescentAnalytic
public import ANNS.ChapterIII.PshReduction

/-! # Local retractions onto arbitrary complex analytic germs -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent

open ComplexGeometry RealEquation ComplexTangent

theorem change {E F : Type} [MetricSpace E] [MetricSpace F]
    (e : E ≃ₜ F) {A : Set F} {x : F}
    (h : LocalRetraction (e ⁻¹' A) (e.symm x)) : LocalRetraction A x := by
  intro V hv
  obtain ⟨W,hw,g,hg,hm,he⟩ := h (e ⁻¹' V) (e.continuous.continuousAt (by simpa using hv))
  refine ⟨e.symm ⁻¹' W,e.symm.continuous.continuousAt hw,e ∘ g ∘ e.symm,
    e.continuous.comp_continuousOn (hg.comp e.symm.continuous.continuousOn
      (fun _ hz => hz)),?_,?_⟩
  · exact fun _ hz => hm hz
  intro y hy
  have ha : e.symm y ∈ e ⁻¹' A := by simpa using hy.2
  rw [Function.comp_apply,Function.comp_apply,he ⟨hy.1,ha⟩,id_eq,e.apply_symm_apply,id_eq]

theorem retract_germ {n : ℕ} {A : Set (H n)} {a : H n} (ha : a ∈ A)
    (h : Oka.Second.AnalyticSetAt A a) : LocalRetraction A a := by
  obtain ⟨m,g,hg,he⟩ := h
  let e := EuclideanSpace.equiv (Fin n) ℂ
  apply change e.toHomeomorph
  have h' : AnalyticAt ℝ (squares g) (e (e.symm a)) := by
    rw [e.apply_symm_apply]
    exact RealEquation.analytic hg
  apply retract_analytic (h'.comp (f:=e) (e.analyticAt _).restrictScalars)
  · exact (show e (e.symm a) ∈ A by simpa)
  have ht : Tendsto e (𝓝 (e.symm a)) (𝓝 a) := by
    simpa using e.continuous.tendsto (e.symm a)
  filter_upwards [ht.eventually he] with z hz
  exact hz.trans RealEquation.zero_iff.symm

end ANNS.ChapterIII.Descent
