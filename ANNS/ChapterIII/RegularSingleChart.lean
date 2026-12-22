module

public import ANNS.ChapterIII.SheetRestriction
public import ANNS.ChapterIII.GlobalSingularWedge

/-! # ANNS III.2.100. Near a regular point all of the proper inverse image lies in one parameter chart -/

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

structure SingleChart (U : Opens (H n)) : Prop where
  target : (U : Set (H n)) ⊆ (a.coord q).target
  covered : ∀ z,s.project z ∈ (a.coord q).source → a.coord q (s.project z) ∈ U →
    z ∈ (b.coord y).source

theorem single_chart_at (hx : x ∈ regularPart R A)
    (hq : x ∈ (a.coord q).source) :
    ∃ (y : s.domain.space) (U : Opens (H n)), a.coord q x ∈ U ∧
      s.SingleChart h a b q y U := by
  obtain ⟨z,hz,he⟩ := s.good_image.ge hx
  let L := s.project '' (b.coord z).sourceᶜ
  have hl : IsClosed L := s.proper.isClosedMap _ (b.coord z).open_source.isClosed_compl
  have hn : x ∉ L := by
    rintro ⟨t,ht,ht'⟩
    have hg := s.good_iff.mpr (show s.project t ∈ regularPart R A from ht'.symm ▸ hx)
    have et : t = z := congrArg Subtype.val (s.good_embedding.injective
      (show s.project (⟨t,hg⟩ : s.good).val = s.project (⟨z,hz⟩ : s.good).val
        from ht'.trans he.symm))
    exact ht (et.symm ▸ b.mem z)
  let V := Atlas.Potential.region ⟨n,a.coord q⟩ ⟨Lᶜ,hl.isOpen_compl⟩
  refine ⟨z,V,Atlas.mem_coords (a := ⟨n,a.coord q⟩) hq hn,fun _ hw ↦ hw.1,?_⟩
  intro t ht hw
  have hv : (a.coord q).symm (a.coord q (s.project t)) ∉ L := hw.2
  rw [(a.coord q).left_inv ht] at hv
  by_contra hn'
  exact hv ⟨t,hn',rfl⟩

def parameterDomain (U : Opens (H n)) : Opens (H p) :=
  Atlas.Potential.region ⟨p,b.coord y⟩
    ⟨s.project ⁻¹' ((a.coord q).source ∩ a.coord q ⁻¹' (U : Set (H n))),
      ((a.coord q).isOpen_inter_preimage U.isOpen).preimage s.proper.continuous⟩

theorem parameter_sub : Substitution (s.viewC h a b y q) (s.parameterDomain h a b q y U) U := by
  refine ⟨fun z hz ↦ ?_,fun _ hz ↦ hz.2.2⟩
  exact Atlas.coord_analytic (b.admitted y) (a.admitted q) (s.regular_map h) _ hz.1 hz.2.1

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
