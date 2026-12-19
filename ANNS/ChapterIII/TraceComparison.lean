module

public import ANNS.ChapterIII.TraceIntegral

/-! # ANNS III.2.97. Agreement on the cycle suffices for any compact extension, and in particular for every cutoff -/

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

variable (g : Form h a C (p * 2)) (hg : IsCompact (supp h a C g ∩ A))

theorem along_eq_current (ha : AnalyticSubset R A) (f : Test h a C K (p * 2))
    (he : ∀ x ∈ A,field h a C g x = field h a C f.val x) :
    s.along h a b C g hg = s.current h a b C K f := by
  have hd := s.density_agrees h a b C g ha he
  rw [s.current_eq h a b C K f,along]
  have ht := s.trace_supported h a b C g hg ha
  rw [hd] at ht
  refine Eq.trans ?_ (s.value_independent h a b C f.val _ _ ht (s.density_supported h a b C K f))
  unfold value
  rw [hd]

theorem remark_2_97 (ha : AnalyticSubset R A) (χ : Cutoff h a (supp h a C g ∩ A)) :
    s.along h a b C g hg = s.current h a b C K (cut h a C K g χ) :=
  s.along_eq_current h a b C K g hg ha _ (fun _ hx ↦ (field_cut_eq h a C K g χ hx).symm)

theorem cutoff_independent (ha : AnalyticSubset R A) (χ ψ : Cutoff h a (supp h a C g ∩ A)) :
    s.current h a b C K (cut h a C K g χ) = s.current h a b C K (cut h a C K g ψ) := by
  have hd : IsCompact (supp h a C g ∩ A) := by
    let := h.hausdorff
    apply χ.compact.of_isClosed_subset (isClosed_closure.inter (analytic_closed ha))
    intro x hx
    apply subset_tsupport
    have he : χ.weight x = 1 := (χ.one_near x hx).eq_of_nhds
    exact he.trans_ne one_ne_zero
  rw [← s.remark_2_97 h a b C K g hd ha χ,← s.remark_2_97 h a b C K g hd ha ψ]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
