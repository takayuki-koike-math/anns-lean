module

public import ANNS.ChapterIII.GramControl
public import ANNS.ChapterIII.ChartTraceTest

/-! # ANNS III.2.103. A strong positive majorant near any given point -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

theorem local_majorant (f : Test h a C K (p*2)) (x : R.space) :
    ∃ g : Test h a C K (p*2),Strong h a C p g.val ∧
      ∀ᶠ y in 𝓝 x,Controls h a C K p f g y := by
  let c := a.coord x
  obtain ⟨u,hu,hk,hd,hr,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (c.open_target.mem_nhds (c.map_source (a.mem x)))
  obtain ⟨M,hM,hb⟩ := Frame.gram_compact hk.isCompact
    ((local_smooth h a C f.val x).continuousOn.mono hu)
  let φ (z : H n) := M * (2 * u z)
  have hs : tsupport φ ⊆ tsupport u := by
    apply closure_mono
    intro z hz hn
    exact hz (by simp [φ,show u z = 0 from hn])
  have hc : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_const.mul hd)
  have hp (z : H n) : 0 ≤ φ z :=
    mul_nonneg hM (mul_nonneg (by norm_num) (hr (mem_range_self z)).1)
  obtain ⟨g,hg,he⟩ := gram_test h a C K p x φ hc hp (hs.trans hu)
    (hk.of_isClosed_subset (isClosed_tsupport _) hs)
  refine ⟨g,hg,?_⟩
  have hn : ∀ᶠ y in 𝓝 x, (1/2 : ℝ) < u (c y) :=
    (hd.continuous.continuousAt.comp (c.continuousAt (a.mem x)))
      (lt_mem_nhds (show (1/2 : ℝ) < u (c x) by rw [hx]; norm_num))
  filter_upwards [hn,c.open_source.mem_nhds (a.mem x)] with y hy hy'
  have hm : c y ∈ tsupport u := subset_tsupport u
    (show c y ∈ Function.support u from ne_of_gt (by linarith))
  exact control_trace h a C K f g (q := x) hy'
    (le_mul_of_one_le_right hM (by linarith : 1 ≤ 2 * u (c y)))
    (hb (c y) hm) (he _ (c.map_source hy'))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
