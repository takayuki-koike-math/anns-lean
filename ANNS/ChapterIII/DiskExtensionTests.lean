module

public import ANNS.ChapterIII.GradientSetBounds
public import ANNS.ChapterIII.PrimePeak
public import ANNS.ChapterIII.DiskCriterionSingular
public import ANNS.ChapterIII.RemovePluripolar
public import ANNS.ChapterIII.LogSumPoles

/-! # ANNS III.2.88. Pullback tests for finite-valued functions on locally embedded sets. -/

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

/-- It suffices to test on open pieces of coordinate spaces. The target
is only a subset. Neither manifold nor reduced-space data enter this condition. -/
structure Tests (Z : Set (H n)) (u : H n → ℝ) : Prop where
  upper : UpperSemicontinuousOn u Z
  pull : ∀ {k : ℕ} {D : Set (H k)} {f : H k → H n}, IsOpen D →
    AnalyticOnNhd ℂ f D → MapsTo f D Z → Psh D (Plane.ofReal (u ∘ f))

theorem Tests.mono (hu : Tests Z u) (hi : W ⊆ Z) : Tests W u :=
  ⟨hu.upper.mono hi,fun ho hf hm => hu.pull ho hf (hm.mono_right hi)⟩

theorem Tests.of_psh (ho : IsOpen U) (hu : Psh U (Plane.ofReal u)) : Tests U u := by
  refine ⟨?_,fun hd hf hm => proposition_2_83 hu ho hd hf hm⟩
  intro x hx c hc
  exact (hu.upper x hx c (WithBot.coe_lt_coe.mpr hc)).mono
    fun _ h => WithBot.coe_lt_coe.mp h

theorem Tests.add (hu : Tests Z u) (hv : Tests Z v) : Tests Z (u + v) := by
  refine ⟨hu.upper.add hv.upper,?_⟩
  intro k D f ho hf hm
  exact (hu.pull ho hf hm).add (hv.pull ho hf hm) ho

theorem Tests.scale_pos (hu : Tests Z u) (hc : 0 < c) :
    Tests Z (fun x => c * u x) := by
  refine ⟨?_,fun ho hf hm => (hu.pull ho hf hm).scale_pos hc ho⟩
  intro x hx b hb
  filter_upwards [hu.upper x hx (b / c) ((lt_div_iff₀' hc).mpr hb)] with y hy
  exact (lt_div_iff₀' hc).mp hy

theorem Tests.comp {f : H m → H n} {D : Set (H m)} (hu : Tests Z u)
    (hf : ∀ x ∈ D, AnalyticAt ℂ f x) (hm : MapsTo f D Z) :
    Tests D (u ∘ f) := by
  refine ⟨hu.upper.comp (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hm,?_⟩
  intro k V g ho hg hi
  exact hu.pull ho (fun z hz => (hf _ (hi hz)).comp (hg z hz)) (hm.comp hi)

theorem Tests.germ {f : H m → H n} {z : H m} (hu : Tests Z u)
    (hf : AnalyticAt ℂ f z) (hm : ∀ᶠ y in 𝓝 z, f y ∈ Z) :
    ∃ D : Set (H m), IsOpen D ∧ z ∈ D ∧ Psh D (Plane.ofReal (u ∘ f)) := by
  obtain ⟨D,hD,ho,hz⟩ := _root_.mem_nhds_iff.mp (hf.eventually_analyticAt.and hm)
  exact ⟨D,ho,hz,hu.pull ho (fun _ h => (hD h).1) (fun _ h => (hD h).2)⟩

theorem psh_sum {ι : Type} [Fintype ι] {F : ι → H n → ℝ}
    (ho : IsOpen U) (h : ∀ i, Psh U (Plane.ofReal (F i))) :
    Psh U (Plane.ofReal fun x => ∑ i, F i x) := by
  exact (finite_sum Finset.univ (F := fun i => Plane.ofReal (F i)) ho
    (fun i _ => h i)).congr ho (fun x _ => by simp only [Finset.sum_apply,Plane.ofReal,WithBot.coe_sum])

theorem Tests.sum_germ {ι : Type} [Fintype ι] {f : ι → H m → H n} {z : H m}
    (hu : Tests Z u) (hf : ∀ i, AnalyticAt ℂ (f i) z)
    (hm : ∀ i, ∀ᶠ y in 𝓝 z, f i y ∈ Z) :
    ∃ D : Set (H m), IsOpen D ∧ z ∈ D ∧
      Psh D (Plane.ofReal fun y => ∑ i, u (f i y)) := by
  obtain ⟨D,hD,ho,hz⟩ := _root_.mem_nhds_iff.mp (Filter.eventually_all.mpr fun i =>
    (hf i).eventually_analyticAt.and (hm i))
  exact ⟨D,ho,hz,psh_sum (F := fun i => u ∘ f i) ho fun i =>
    hu.pull ho (fun _ h => (hD h i).1) (fun _ h => (hD h i).2)⟩

end ANNS.ChapterIII.DiskExtension

