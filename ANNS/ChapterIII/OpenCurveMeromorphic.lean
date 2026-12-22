module

public import ANNS.ChapterIII.OpenIsolated
public import ANNS.ChapterIII.CurveScalarChart
public import Mathlib.Analysis.Meromorphic.Basic

/-! # ANNS III.2, pp. 515 and 517–518. Meromorphic germs and chart-independent prescribed principal parts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard ANNS.ChapterIII.FiberExpansion.CechOne
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {ι : Type}
  {V : ι → Opens X} {P : ι → X → ℂ} {x : X}

open TranslationCurve (chart center good_chart_iff chart_good)
variable (b : M.Pure 1) {f : X → ℂ} {S : Set X} {p : S → X → ℂ}

/-- Meromorphic at x in a scalar coordinate. The value at a pole is ignored. -/
def meromorphicAt (b : M.Pure 1) (f : X → ℂ) (x : X) :=
  MeromorphicAt (f ∘ (chart b x).symm) (chart b x x)

variable {b}

theorem change_chart (hf : meromorphicAt b f x) {i : X}
    (hi : x ∈ (chart b i).source) :
    MeromorphicAt (f ∘ (chart b i).symm) (chart b i x) := by
  let e := chart b i
  let d := chart b x
  have ha := (good_chart_iff hi).mp (chart_good (center b x))
  have hm : MeromorphicAt (f ∘ d.symm) ((d ∘ e.symm) (e x)) := by
    rw [comp_apply,e.left_inv hi]
    exact hf
  apply (hm.comp_analyticAt ha).congr
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [(e.tendsto_symm hi).eventually
    (d.eventually_left_inverse (center b x))] with z hz
  exact congrArg f hz

theorem regular_off (hf : meromorphicAt b f x) :
    ∀ᶠ y in 𝓝[≠] x,M.Good f y := by
  let e := chart b x
  have he := center b x
  have hm : MeromorphicAt (f ∘ e.symm) (e x) := hf
  rw [eventually_nhdsWithin_iff]
  filter_upwards [e.open_source.mem_nhds he,(e.continuousAt he).eventually
    (eventually_nhdsWithin_iff.mp hm.eventually_analyticAt)] with y hy ha hn
  exact (good_chart_iff hy).mpr (ha (fun h => hn (e.injOn hy he h)))

/-- A global representative on every chart, with the prescribed germs modulo
holomorphic functions, when the additive obstruction group vanishes. -/
theorem mittag_leffler_of_vanishing (h0 : Subsingleton (Hs (functions M) 1))
    (hc : IsClosed S) (hd : IsDiscrete S) (hp : ∀ i,meromorphicAt b (p i) i.val) :
    ∃ f : X → ℂ,(∀ x,meromorphicAt b f x) ∧ (∀ x ∉ S,M.Good f x) ∧
      ∀ i,M.Good (f - p i) i.val := by
  obtain ⟨f,hf,hh⟩ := prescribed (p:=p) h0 hc hd (fun i => regular_off (hp i))
  refine ⟨f,fun x => ?_,hf,hh⟩
  by_cases hx : x ∈ S
  · let i : S := ⟨x,hx⟩
    have ha := ((good_chart_iff (center b x)).mp (hh i)).meromorphicAt
    have hm : MeromorphicAt (p i ∘ (chart b x).symm) (chart b x x) := hp i
    apply (ha.add hm).congr
    filter_upwards with z
    exact sub_add_cancel (f _) (p i _)
  exact ((good_chart_iff (center b x)).mp (hf x hx)).meromorphicAt

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
