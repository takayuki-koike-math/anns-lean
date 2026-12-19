module

public import ANNS.ChapterIII.TraceComparison

/-! # ANNS III.2.97. Compact cycles, compact tests, independence from the source and compact support -/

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

theorem trace_compact (g : Form h a C k) (ha : IsCompact A) :
    IsCompact (supp h a C g ∩ A) :=
  ha.inter_left isClosed_closure

theorem trace_test (ha : AnalyticSubset R A) (f : Test h a C K k) :
    IsCompact (supp h a C f.val ∩ A) :=
  (carrier h a C K f).isCompact.inter_right (analytic_closed ha)

theorem along_test (ha : AnalyticSubset R A) (f : Test h a C K (p * 2)) :
    s.along h a b C f.val (trace_test h a C K ha f) = s.current h a b C K f :=
  s.along_eq_current h a b C K f.val _ ha f (fun _ _ ↦ rfl)

theorem along_unique (ha : AnalyticSubset R A) (g : Form h a C (p * 2))
    (hg : IsCompact (supp h a C g ∩ A)) (u : Source R A) (c : u.smooth.chart.atlas.Pure p) :
    s.along h a b C g hg = u.along h a c C g hg := by
  let := h.hausdorff
  let := h.countable
  let := a.charted
  let := ChartedSpace.locallyCompactSpace (H n) R.space
  let K := CompactExhaustion.choice R.space
  obtain ⟨χ⟩ := exists_cutoff h a hg
  rw [s.remark_2_97 h a b C K g hg ha χ,u.remark_2_97 h a c C K g hg ha χ,
    s.current_unique h a b C K u c]

def compactSupport (r : ℕ) (T : StrongDual ℂ (Test h a C K r)) :=
  ∃ L : Compacts R.space,supportedOn h a C K L r T

theorem current_compact (ha : AnalyticSubset R A) (hc : IsCompact A) :
    compactSupport h a C K (p * 2) (s.current h a b C K) :=
  ⟨⟨A,hc⟩,s.support_subset h a b C K ha⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
