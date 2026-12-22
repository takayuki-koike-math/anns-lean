module

public import ANNS.ChapterIII.DiskExtensionTests

/-! # ANNS III.2.88. Testing inequalities outside analytic subgerms via sets of measure zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open MeasureTheory Poles
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : Set E} {a : E}

theorem local_null (ha : AnalyticSetAt Z x) (hn : ∃ᶠ z in 𝓝 x, z ∉ Z) :
    ∃ D ∈ 𝓝 x, IsOpen D ∧ ∀ᵐ z ∂volume.restrict D, z ∉ Z := by
  obtain ⟨k,f,hf,he⟩ := ha
  have hs : ∃ i, ∃ᶠ z in 𝓝 x, f i z ≠ 0 := by
    by_contra! h
    apply hn
    filter_upwards [he,Filter.eventually_all.mpr h] with z hz hv
    exact not_not.mpr (hz.mpr hv)
  obtain ⟨i,hi⟩ := hs
  obtain ⟨W,hW,ho,hx⟩ := _root_.mem_nhds_iff.mp ((hf i).eventually_analyticAt.and he)
  have hp := log_psh (f := f i) ho fun _ h => (hW h).1
  have hne : x ∈ closure {z | (single ∘ f i) z ≠ ⊥} :=
    mem_closure_iff_frequently.mpr (hi.mono fun y hy => by
      change single (f i y) ≠ ⊥
      rw [single,ite_eq_right hy]
      exact WithBot.coe_ne_bot)
  obtain ⟨D,hd,hdo,hae,_⟩ := hp.local_ball volume ho hx hne
  refine ⟨D ∩ W,inter_mem hd (ho.mem_nhds hx),hdo.inter ho,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
    ae_restrict_mem (hdo.inter ho).measurableSet] with z hz hz' h
  exact hz (by simp [single,((hW hz'.2).2.mp h) i])

theorem extend_bound (ho : IsOpen U) (hx : x ∈ U) (hp : Psh U (Plane.ofReal u))
    (ha : AnalyticSetAt Z x) (hn : ∃ᶠ z in 𝓝 x, z ∉ Z)
    (he : ∀ᶠ z in 𝓝 x, z ∉ Z → u z ≤ c) :
    u x ≤ c := by
  obtain ⟨D,hd,hdo,hae⟩ := local_null ha hn
  obtain ⟨V,hi,hv,hxv⟩ := _root_.mem_nhds_iff.mp
    ((ho.eventually_mem hx).and ((eventually_mem_set.mpr hd).and he))
  have hh : ∀ᵐ y ∂volume.restrict V, y ∉ Z :=
    ae_restrict_of_ae_restrict_of_subset (fun _ h => (hi h).2.1) hae
  apply WithBot.coe_le_coe.mp
  apply (hp.mono (show V ⊆ U from fun _ h => (hi h).1)).le_of_ae
    (μ := volume) hv (constant V (↑c)).upper _ hxv
  filter_upwards [hh,ae_restrict_mem hv.measurableSet] with y hy hy'
  exact WithBot.coe_le_coe.mpr ((hi hy').2.2 hy)

/-- A version allowing a singular analytic source. Every smooth pullback
which lies in the analytic set must satisfy the submean inequality. -/
theorem test_bound [FiniteDimensional ℂ E] {f : E → ℝ} (ha : AnalyticSetAt A a)
    (hb : AnalyticSetAt B a) (h : a ∈ closure (A \ B))
    (ht : ∀ {k : ℕ} {b : H k} {g : H k → E}, AnalyticAt ℂ g b → g b = a →
      (∀ᶠ y in 𝓝 b, g y ∈ A) → ∃ D : Set (H k), IsOpen D ∧ b ∈ D ∧
        Psh D (Plane.ofReal (f ∘ g)))
    (he : ∀ᶠ y in 𝓝 a, y ∈ A → y ∉ B → f y ≤ c) : f a ≤ c := by
  by_cases hq : a ∈ B
  · obtain ⟨k,b,g,hg,hx,hi,hn⟩ := GradientGraph.test_map ha hb hq h
    obtain ⟨D,ho,hd,hp⟩ := ht hg hx hi
    have hB : AnalyticSetAt (g ⁻¹' B) b := AnalyticSetAt.pullback g hg (hx.symm ▸ hb)
    have h' : f (g b) ≤ c := by
      apply extend_bound ho hd hp hB hn
      filter_upwards [hi,hg.continuousAt.eventually (show ∀ᶠ y in 𝓝 (g b),
        y ∈ A → y ∉ B → f y ≤ c by rwa [hx])] with y hy he'
      exact he' hy
    rwa [hx] at h'
  have hA : a ∈ A := by
    by_contra hn
    apply mem_closure_iff_frequently.mp h
    filter_upwards [Oka.Third.analytic_away ha hn] with y hy h'
    exact hy h'.1
  exact he.self_of_nhds hA hq

end ANNS.ChapterIII.DiskExtension


