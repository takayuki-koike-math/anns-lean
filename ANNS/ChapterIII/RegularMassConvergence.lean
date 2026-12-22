module

public import ANNS.ChapterIII.CycleRestrictionPositive

/-! # ANNS III.2.100. L¹ convergence on each coordinate part of Areg including compact sets meeting Asing -/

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

variable {s h a b q} {V : Opens (H n)}

theorem IntegrableAlong.mono (hu : s.IntegrableAlong h a b q U u) (hi : V ≤ U) :
    s.IntegrableAlong h a b q V u :=
  fun y D hd hs hf ↦ hu y D hd hs (fun _ h' ↦ hi (hf h'))

theorem IntegrableAlong.L1_convergence (hu : s.IntegrableAlong h a b q U u)
    (hd : Descent U u G) (y : s.domain.space) (D : Set (Model p))
    (hc : IsCompact D) (hs : D ⊆ s.patch h a b q y) (hf : MapsTo (s.view h a b y q) D U) :
    Tendsto (fun j ↦ ∫ z in D ∩ s.sheetsOn h a b q y,
        |G j (s.view h a b y q z) - realValue u (s.view h a b y q z)| *
        Frame.J (s.plane h a b q y z)) atTop (𝓝 0) := by
  let Q : Piece p n := {
    box := D, compact := hc, F := s.view h a b y q, L := s.plane h a b q y
    w := fun _ ↦ 1
    point := fun _ hz ↦ (s.view_diff h a b y q (hs hz).1 (hs hz).2).continuousAt.continuousWithinAt
    frame := (s.plane_continuous h a b q y).mono hs
    weight := continuousOn_const
    nonneg := fun _ _ ↦ zero_le_one }
  have h₀ := hu y D hc hs hf
  dsimp only [IntegrableOn] at h₀
  rw [s.regular_box h a b q y hs] at h₀
  simp_rw [s.regular_box h a b q y hs]
  exact Q.L1_convergence hd hf ⟨h₀.1,h₀.2⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
