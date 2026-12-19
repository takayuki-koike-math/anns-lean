module

public import ANNS.ChapterIII.HorizontalTests

/-! # ANNS III.2.99. Proper analytic subloci on a prime divisor have measure zero upstairs -/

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

open Slicing

theorem hits_dense (ha : AnalyticSubset R A) (hd : closure (A \ B) = A)
    (z : s.domain.space) : ∃ y ∈ connectedComponent z,s.project y ∉ B := by
  obtain ⟨u,hu,he⟩ := hits_component s.modification s.smooth z
  let v : s.good := ⟨u,he⟩
  let f := fun w : s.good ↦ s.project w.val
  have hc : Subtype.val ⁻¹' connectedComponent z ∈ 𝓝 v :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (show connectedComponent z ∈ 𝓝 u by
        rw [connectedComponent_eq hu]
        exact Principal.component_mem s.smooth u)
  rw [s.good_embedding.nhds_eq_comap] at hc
  obtain ⟨D,hD,hc⟩ := mem_comap.mp hc
  have hr : f v ∈ regularPart R A := s.good_iff.mp v.property
  have hs : (singularPart R A)ᶜ ∈ 𝓝 (f v) := (singularPart_closed R A).isOpen_compl.mem_nhds
    (by rw [parts ha];exact fun h' ↦ h'.2 hr)
  have hcl : f v ∈ closure (A \ B) := hd.ge (SmoothLocus.regularPart_sub ha hr)
  obtain ⟨x,⟨hx,hb⟩,hx',h'⟩ :=
    ((mem_closure_iff_frequently.mp hcl).and_eventually
      (eventually_mem_set.mpr (inter_mem hD hs))).exists
  have hxreg : x ∈ regularPart R A := by
    by_contra hn
    exact h' ((parts ha).ge ⟨hx,hn⟩)
  obtain ⟨y,hy,rfl⟩ := s.good_image.ge hxreg
  exact ⟨y,hc (show (⟨y,hy⟩ : s.good) ∈ f ⁻¹' D from hx'),hb⟩

theorem proper_ae (ha : AnalyticSubset R A) (hb : AnalyticSubset R B)
    (hd : closure (A \ B) = A) (y : s.domain.space) :
    ∀ᵐ z ∂(volume : Measure (Model p)),z ∈ (coord b y).target →
      s.project ((coord b y).symm z) ∉ B := by
  let V := Measure.map (Atlas.Paired.join p) volume
  have : V.IsAddHaarMeasure := (Atlas.Paired.join p).isAddHaarMeasure_map volume
  have H := Atlas.analytic_polar (analytic_atlas s.smooth (analytic_preimage hb s.arrow))
    (s.hits_dense ha hd)
  have he := H.pluripolar.ae_outside (b.admitted y) V univ
  have ht := (ae_restrict_iff' (Atlas.open_coords _ isOpen_univ).measurableSet).mp he
  exact (ae_of_ae_map (Atlas.Paired.join p).continuous.measurable.aemeasurable ht).mono
    (fun _ hz hy ↦ hz ⟨hy.2,trivial⟩)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
