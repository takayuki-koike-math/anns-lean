module

public import ANNS.ChapterIII.CycleTransport
public import ANNS.ChapterIII.MassChange

/-! # ANNS III.2.100. Intrinsic local mass tested on compact sets before removing the exceptional locus -/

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
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Family p n}
    {T : Field (Current D) n}

def localPiece (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p) (q : R.space) (y : s.domain.space)
    (E : Set (Model p)) (hc : IsCompact E) (hs : E ⊆ s.patch h a b q y) :
    Piece p n := {
    box := E, compact := hc, F := s.view h a b y q, L := s.plane h a b q y
    w := fun _ ↦ 1
    point := fun _ hz ↦ (s.view_diff h a b y q (hs hz).1 (hs hz).2).continuousAt.continuousWithinAt
    frame := (s.plane_continuous h a b q y).mono hs
    weight := continuousOn_const
    nonneg := fun _ _ ↦ zero_le_one }

variable {s b}

theorem local_mass_iff :
    s.IntegrableAlong h a b q U u ↔
    ∀ (y : s.domain.space) (E : Set (Model p)) (hc : IsCompact E) (hs : E ⊆ s.patch h a b q y),
      MapsTo (s.view h a b y q) E U → (s.localPiece h a b q y E hc hs).Admissible u := by
  unfold IntegrableAlong
  refine forall_congr' fun y ↦ forall_congr' fun E ↦ forall_congr' fun hc ↦
    forall_congr' fun hs ↦ forall_congr' fun _ ↦ ?_
  dsimp only [IntegrableOn]
  rw [s.regular_box h a b q y hs]
  exact ⟨fun t ↦ ⟨t.1,t.2⟩,fun t ↦ ⟨t.finite,t.integrable⟩⟩

theorem IntegrableAlong.shift (hu : s.IntegrableAlong h a b q U u) (he : Shift U v u) :
    s.IntegrableAlong h a b q U v := by
  obtain ⟨r,hr,he⟩ := he
  refine local_mass_iff.mpr fun y E hc hs hf ↦ ?_
  let P := s.localPiece h a b q y E hc hs
  have hC : ContDiffOn ℝ ∞ r U := Complex.reCLM.contDiff.comp_contDiffOn (hr.smooth U.isOpen)
  exact P.transferred hf (local_mass_iff.mp hu y E hc hs hf)
    (P.of_continuous hC.continuousOn hf) he

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
