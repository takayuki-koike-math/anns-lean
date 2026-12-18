module

public import ANNS.ChapterIII.ParameterCentre

/-! # ANNS III.2.44. The analytic local inverse on the original subset near any centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

theorem LocalSheet.translate {z : V} (h : LocalSheet π (centered Z a) z) :
    LocalSheet (fun x ↦ π (x - a)) Z (z + a) := by
  obtain ⟨hf,s,hs,he,hu,hv⟩ := h
  have h1 : AnalyticAt ℂ (fun x ↦ x - a) (z + a) := analyticAt_id.sub analyticAt_const
  refine ⟨hf.comp_of_eq h1 (add_sub_cancel_right z a),fun y ↦ s y + a,?_,?_,?_,?_⟩
  · simp only [add_sub_cancel_right]
    exact hs.add analyticAt_const
  · simp only [add_sub_cancel_right,he]
  · simp only [add_sub_cancel_right]
    filter_upwards [hu] with y hy
    exact hy
  have ht : Tendsto (fun x : V ↦ x - a) (𝓝 (z + a)) (𝓝 z) := by
    simpa only [add_sub_cancel_right] using h1.continuousAt.tendsto
  filter_upwards [ht.eventually hv]
    with w hw hw'
  simp only [hw (show w - a ∈ centered Z a from by simpa [centered] using hw'),sub_add_cancel]

theorem LocalSheet.of_inter {z : V} (h : LocalSheet π (Z ∩ T) z) (ho : IsOpen T) :
    LocalSheet π Z z := by
  apply h.congr
  filter_upwards [ho.mem_nhds h.mem.2] with w hw
  exact ⟨And.left,fun hz ↦ ⟨hz,hw⟩⟩

theorem movedSheet (Z : Set V) (a : V) {T : Set V} (ho : IsOpen T)
    {U : Set B} {q : ℕ} (P : Parametrized π (centered Z a ∩ T) U d q)
    {z : V} (hz : z ∈ overSet π (centered Z a ∩ T) (away U d)) :
    LocalSheet (fun x ↦ π (x-a)) Z (z+a) :=
  ((P.data.sheet _ hz.2 z ⟨hz.1,rfl⟩).of_inter ho).translate

end ANNS.ChapterIII.Parametrization
