module

public import ANNS.ChapterIII.SeriesBox
public import ANNS.ChapterIII.LiftRegularCoordinates

/-! # ANNS III.2.100. Strict positivity of the induced volume at every regular point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space}  {n m k p : ℕ}
    {A B : Set R.space}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open ComplexGeometry.AnalyticGeometry.Integration.Source
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open scoped TensorProduct
variable {Ω U V D : Opens (H n)} (q : R.space)
    (W : Window h a q Ω U) (y : s.domain.space) (w : s.domain.space → ℝ)

namespace Param

open Cartier.Puncture Cartier.Pullback

def Immersed : Prop := ∀ z,Function.Surjective (sharp s.arrow z)

theorem immersed_regular (ha : AnalyticSubset R A) :
    (regularParam (example_2_31_i h) ha).Immersed := by
  intro z
  exact comp_surj z (openStalk (inclusion (subspace R A) (locus R A)) z).surjective
    ((vanishing R A).germRestrict_surjective _)

variable {s h a b q y}

theorem lift_function {z : s.domain.space} (hz : s.Immersed)
    {O : Opens s.domain.space} (ho : z ∈ O) {g : s.domain.space → ℂ}
    (hg : ∀ w ∈ O,s.smooth.chart.atlas.Good g w) (h : IsComplexManifold R) :
    ∃ f : R.space → ℂ,h.chart.atlas.Good f (s.project z) ∧
      g =ᶠ[𝓝 z] f ∘ s.project := by
  obtain ⟨u,hu⟩ := (Reconstruction.represents_iff s.smooth.chart.patches).mpr hg
  obtain ⟨v,hv⟩ := hz z (ComplexGeometry.QuotientCoherence.germAt s.domain ho u)
  obtain ⟨L,hl,w,rfl⟩ := R.space.presheaf.exists_germ_eq v
  rw [sharp_germ] at hv
  obtain ⟨N,hn,i,j,he⟩ := s.domain.space.presheaf.germ_eq z _ ho _ _ hv
  let f (t : R.space) := if ht : t ∈ L then R.value (U := L) ⟨t,ht⟩ w else 0
  have hf' (x : L) : f x.val = R.value x w := dite_eq_left x.property
  have hf : Represents (X := R) L f := ⟨w,fun x ↦ (hf' x).symm⟩
  refine ⟨f,(Reconstruction.represents_iff h.chart.patches).mp hf _ hl,?_⟩
  filter_upwards [N.isOpen.mem_nhds hn] with t ht
  have he' := congrArg (s.domain.value (U := N) ⟨t,ht⟩) he
  exact (hu ⟨t,j.le ht⟩).symm.trans ((LocRingSpC.value_res j.le u ⟨t,ht⟩).symm.trans
    (he'.symm.trans ((LocRingSpC.value_res i.le _ ⟨t,ht⟩).trans
    ((remark_3_95 s.arrow (V := L) ⟨t,i.le ht⟩ w).trans (hf' ⟨_,i.le ht⟩).symm))))

theorem lift_coordinates (h : IsComplexManifold R) (b : s.smooth.chart.atlas.Pure p)
    {z : s.domain.space} (hg : s.Immersed) (hz : z ∈ (b.coord y).source) :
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
    (hg : s.Immersed) :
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
    s.continuous.continuousAt.comp hu
  filter_upwards [hu he,hd ((a.coord q).open_source.mem_nhds hq),
    (b.coord y).open_target.mem_nhds hm] with l hl hl' hl''
  exact (congrArg f ((a.coord q).left_inv hl')).trans (hl.symm.trans ((b.coord y).right_inv hl''))

end Param

end ANNS.ChapterIII.RegularIntegration
