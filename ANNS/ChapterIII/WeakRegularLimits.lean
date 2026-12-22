module

public import ANNS.ChapterIII.BumpFunctionSpace
public import Oka.NormalizeWeak

/-! # ANNS III.2.157. Compact limits tested by a local analytic retraction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge.Singular

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}

open Oka.Grauert.Normalize
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {D : Set E} {b : E → X}
variable {Z : Set E} {u : X → E} {v : E → X} {g : E → E}

theorem extend_continuous (f : C(U,ℂ)) : ContinuousOn (extend f) (U : Set X) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact f.continuous.congr fun y => (extend_val f y).symm

theorem compact_limit [LocallyCompactSpace X] {F : ℕ → C(U,ℂ)}
    (l : Tendsto F atTop (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun n => extend (F n)) (extend f) atTop (U : Set X) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simp only [Function.comp_def,extend_val]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp l

/-- Pull compact convergence back to a fixed open neighbourhood, independent
    of the terms of the converging sequence. -/
theorem through [LocallyCompactSpace X] [FiniteDimensional ℂ E] {F : ℕ → C(U,ℂ)}
    (l : Tendsto F atTop (𝓝 f)) (d : IsOpen D) (c : ContinuousOn b D)
    (m : MapsTo b D (U : Set X))
    (t : ∀ n, AnalyticOnNhd ℂ (extend (F n) ∘ b) D) :
    AnalyticOnNhd ℂ (extend f ∘ b) D := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  apply Oka.Cauchy.analyticOnNhd_of_differentiableOn d
  refine (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv d
    (fun n => (t n).differentiableOn) ?_).1
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact d).mpr
  intro K i k
  have a := (tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen).mp (compact_limit l)
    (b '' K) (image_subset_iff.mpr (m.mono_left i)) (k.image_of_continuousOn (c.mono i))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a ε h] with n y
  exact fun z hz => y _ (mem_image_of_mem _ hz)

theorem germ_regular (t : Regular A f) (h : x ∈ U) : Hol A x (extend f) :=
  ⟨U,h,regular_iff.mp t⟩

/-- An ambient map landing in the chart transports every holomorphic germ. -/
theorem germ_pull {z : E} (m : Model A Z u v (v (g z))) (e : u (v (g z)) = g z)
    (k : AnalyticAt ℂ g z) (r : ∀ᶠ w in 𝓝 z, g w ∈ Z) :
    ContinuousAt (v ∘ g) z ∧ ∀ f : X → ℂ, Hol A (v (g z)) f →
      AnalyticAt ℂ (f ∘ (v ∘ g)) z := by
  have d : Tendsto g (𝓝 z) (𝓝[Z] (u (v (g z)))) := by
    rw [e]
    exact tendsto_nhdsWithin_iff.mpr ⟨k.continuousAt,r⟩
  have a := m.atPoint.back.comp d
  refine ⟨a,fun f h => ?_⟩
  obtain ⟨j,vj,o⟩ := (m.atPoint.represent f).mp h
  apply (vj.comp_of_eq k e.symm).congr
  filter_upwards [a.eventually o,d.eventually m.atPoint.right] with w hw r
  simp only [Function.comp_apply] at hw ⊢
  rw [hw,r]

end ANNS.ChapterIII.Bumping.Runge.Singular

