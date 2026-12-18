module

public import ANNS.ChapterIII.AvoidingProjection

/-! # ANNS III.2.43. Translation to an arbitrary centre in the same local ring of holomorphic germs -/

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

def centered (Z : Set V) (a : V) := (fun z ↦ z + a) ⁻¹' Z

omit [NormedSpace ℂ V] in
theorem eventually_center (a : V) {P : V → Prop} :
    (∀ᶠ z in 𝓝 a, P z) ↔ ∀ᶠ z in 𝓝 0, P (z+a) := by
  have ht : Tendsto (fun z : V ↦ z + a) (𝓝 0) (𝓝 a) := by
    simpa [Pi.add_def, Pi.sub_def] using (continuous_id.add (continuous_const (y := a))).tendsto (0 : V)
  have ht' : Tendsto (fun z : V ↦ z - a) (𝓝 a) (𝓝 0) := by
    simpa [Pi.add_def, Pi.sub_def] using (continuous_id.sub (continuous_const (y := a))).tendsto a
  refine ⟨ht.eventually,fun h ↦ ?_⟩
  filter_upwards [ht'.eventually h] with z hz
  rwa [sub_add_cancel] at hz

theorem centered_analytic (h : AnalyticSetAt Z a) : AnalyticSetAt (centered Z a) 0 := by
  obtain ⟨n,f,hf,he⟩ := h
  exact ⟨n,fun i z ↦ f i (z+a),fun i ↦ (hf i).comp_of_eq
    (analyticAt_id.add analyticAt_const) (zero_add a),(eventually_center _).mp he⟩

theorem centered_ideal (Z : Set V) (a : V) : ideal (centered Z a) 0 = ideal Z a := by
  apply Ideal.ext
  intro u
  obtain ⟨f,hf,rfl⟩ := exists_germAt_representative u a
  have ht : AnalyticAt ℂ (fun z ↦ f (z+a)) 0 :=
    hf.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add a)
  rw [mem_ideal hf,eventually_center a]
  have he := mem_ideal (Z := centered Z a) ht
  rw [germAt_zero_center] at he
  exact he

theorem centered_dimension (Z : Set V) (a : V) :
    ringKrullDim (Oka.Third.LocalRing (centered Z a) 0) = ringKrullDim (Oka.Third.LocalRing Z a) := by
  unfold Oka.Third.LocalRing
  rw [centered_ideal]

end ANNS.ChapterIII.Parametrization
