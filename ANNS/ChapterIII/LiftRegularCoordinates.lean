module

public import ANNS.ChapterIII.ImmersedGram
public import ANNS.ChapterIII.RegularSheetStalk

/-! # ANNS III.2.100. Holomorphic left inverses along the regular locus, obtained from the coordinate germs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (y : s.domain.space) {u : H n → WithBot ℝ}

variable {s h a b C K q y} {T₀ : StrongDual ℂ (Test h a C K (p*2))}

theorem lift_coordinates (h : IsComplexManifold R) (b : s.smooth.chart.atlas.Pure p)
    {z : s.domain.space} (hg : z ∈ s.good) (hz : z ∈ (b.coord y).source) :
    ∃ f : R.space → H p,(∀ i,h.chart.atlas.Good (fun t ↦ f t i) (s.project z)) ∧
      (b.coord y : s.domain.space → H p) =ᶠ[𝓝 z] f ∘ s.project := by
  let O : Opens s.domain.space := ⟨(b.coord y).source,(b.coord y).open_source⟩
  have hc (i : Fin p) (w) (hw : w ∈ O) :
      s.smooth.chart.atlas.Good (fun t ↦ b.coord y t i) w :=
    Atlas.good_back (b.admitted y) hw ((ContinuousLinearMap.proj i : H p →L[ℂ] ℂ).analyticAt _)
  choose f hf he using fun i ↦ lift_function hg (show z ∈ O from hz) (hc i) h
  refine ⟨fun t i ↦ f i t,hf,?_⟩
  filter_upwards [eventually_all.mpr he] with t ht
  exact funext (fun i ↦ ht i)

theorem gram_regular {z : Model p} (hz : z ∈ s.patch h a b q y)
    (hg : (coord b y).symm z ∈ s.good) :
    0 < Frame.J (s.plane h a b q y z) := by
  let w := Atlas.Paired.join p z
  let t := (b.coord y).symm w
  have hm : w ∈ (b.coord y).target := hz.1.2
  have hq : s.project t ∈ (a.coord q).source := hz.2
  obtain ⟨f,hf,he⟩ := lift_coordinates h b (y := y) hg ((b.coord y).map_target hm)
  have ha : AnalyticAt ℂ (f ∘ (a.coord q).symm) (a.coord q (s.project t)) :=
    analyticAt_pi_iff.mpr fun i ↦ (Atlas.good_iff (a.admitted q) hq).mp (hf i)
  apply Frame.gram_positive (s.view_analytic h a b y q hz.1 hz.2).differentiableAt
    ha.differentiableAt
  have hu := (b.coord y).continuousAt_symm hm
  have hd : ContinuousAt (s.project ∘ (b.coord y).symm) w :=
    s.proper.continuous.continuousAt.comp hu
  filter_upwards [hu he,hd ((a.coord q).open_source.mem_nhds hq),
    (b.coord y).open_target.mem_nhds hm] with l hl hl' hl''
  exact (congrArg f ((a.coord q).left_inv hl')).trans (hl.symm.trans ((b.coord y).right_inv hl''))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
