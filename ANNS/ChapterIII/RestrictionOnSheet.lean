module

public import ANNS.ChapterIII.UnbufferedUniqueness
public import ANNS.ChapterIII.BranchCriterion

/-! # ANNS III.2.100. Identification on the regular locus with ordinary restriction followed by integration -/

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

variable {V : Opens (H n)} {S : Field (Current Ω) n}

theorem IsWedge.on_sheet (hs : IsWedge h a C K q T₀ V Ω u S)
    (ht : IsIntegral h a C K A p T₀)
    (hh : s.SingleChart h a b q y U) (W : Window h a q Ω U)
    (hu : Psh U u) (hm : s.IntegrableAlong h a b q U u)
    (η : Field (Bidegree.Test Ω) n) :
    action Ω S η = (2:ℂ)^p * action (s.parameterDomain h a b q y U)
      (PotentialCurrent.current (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q))
      (hh.proper.pullTest (Restriction.push (W.inner.trans W.outer) η)) := by
  have hp := hm.potential hu y
  let Q := hh.proper.family W.compact W.outer
  have ha := hh.proper.admissible W.compact W.outer hp
  have hg : IsWedge h a C K q T₀ U Ω u (Q.wedge Ω ha) :=
    ⟨_,⟨_,hh.realizes ht W,ha,rfl⟩,rfl⟩
  rw [hs.unique_on hg (hu.mono (W.inner.trans W.outer))]
  exact hh.proper.compact_wedge W.compact W.outer W.inner hp η

theorem IsWedge.usual (hs : IsWedge h a C K q T₀ V Ω u S)
    (ht : IsIntegral h a C K A p T₀)
    (hh : s.SingleChart h a b q y U) (W : Window h a q Ω U)
    (hu : Potential U u) (hm : s.IntegrableAlong h a b q U u) :
    ∃! T : Field (Current (s.parameterDomain h a b q y U)) p,
      PotentialCurrent.Pull (s.viewC h a b y q) (PotentialCurrent.current U u) T ∧
      ∀ η,action Ω S η = (2:ℂ)^p * action (s.parameterDomain h a b q y U) T
        (hh.proper.pullTest (Restriction.push (W.inner.trans W.outer) η)) :=
  ⟨_,⟨hm.pull hu y,hs.on_sheet ht hh W hu.psh hm⟩,fun _ hT ↦ hT.1.unique (hm.pull hu y)⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
