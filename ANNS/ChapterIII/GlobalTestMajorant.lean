module

public import ANNS.ChapterIII.LocalTestMajorant

/-! # ANNS III.2.103. One strongly positive smooth compact test controls an arbitrary test on all complex planes -/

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

theorem compact_majorant (f : Test h a C K (p*2)) {D : Set R.space} (hd : IsCompact D) :
    ∃ g : Test h a C K (p*2),Strong h a C p g.val ∧
      ∀ x ∈ D,Controls h a C K p f g x := by
  refine hd.induction_on ⟨0,zero_strong h a C K p,by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨g,hg,he⟩
    exact ⟨g,hg,fun x hx ↦ he x (huv hx)⟩
  · rintro u v ⟨g,hg,he⟩ ⟨l,hl,hd⟩
    exact ⟨g+l,add_strong h a C K hg hl,control_union h a C K hg hl he hd⟩
  intro x _
  obtain ⟨g,hg,he⟩ := local_majorant h a C K f x
  exact ⟨{y | Controls h a C K p f g y},mem_nhdsWithin_of_mem_nhds he,g,hg,fun _ hy ↦ hy⟩

theorem global_majorant (f : Test h a C K (p*2)) :
    ∃ g : Test h a C K (p*2),Strong h a C p g.val ∧
      ∀ x,Controls h a C K p f g x := by
  obtain ⟨g,hg,he⟩ := compact_majorant h a C K f (carrier h a C K f).isCompact
  refine ⟨g,hg,fun x ↦ ?_⟩
  by_cases hx : x ∈ carrier h a C K f
  · exact he x hx
  intro L
  have hz := atPoint_zero h a C (field_off h a C f.val hx)
  rw [hz]
  change ‖(0:ℂ)‖ ≤ _
  rw [norm_zero]
  exact eval_nonneg h a C K hg x L

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
