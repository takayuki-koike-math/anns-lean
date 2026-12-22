module

public import ANNS.ChapterIII.CycleWindowRestriction

/-! # ANNS III.2.100. Restricting a realized cycle to any smaller open domain without choosing a new compact window -/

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

theorem Realizes.mono (hQ : Realizes h a C K q T₀ U Ω Q) (hi : D ≤ Ω) :
    Realizes h a C K q T₀ U D Q := by
  refine ⟨hi.trans hQ.sub,Set.Subset.trans hi hQ.chart,hQ.inside,fun η f he ↦ ?_⟩
  rw [← hQ.value _ _ (he.push hi),Family.functional_apply,Family.functional_apply]
  apply Finset.sum_congr rfl
  intro i _
  let P := Q.sheet i
  change (∫ z in P.box,P.atPoint (fun _ ↦ 1) η z) =
    ∫ z in P.box,P.atPoint (fun _ ↦ 1) (Restriction.push hi η) z
  simp only [Piece.atPoint,ev_push]

theorem IsWeighted.mono (hs : IsWeighted h a C K q T₀ U Ω u S) (hi : D ≤ Ω) :
    IsWeighted h a C K q T₀ U D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨Q,hQ,ha,rfl⟩ := hs
  refine ⟨Q,hQ.mono hi,ha,?_⟩
  apply action_ext
  intro φ w
  rw [restrict_action,Family.weighted_action,Family.weighted_action,
    Family.functional_apply,Family.functional_apply]
  apply Finset.sum_congr rfl
  intro i _
  let P := Q.sheet i
  let η := φ ⊗ₜ[ℂ] w
  change (∫ z in P.box,P.atPoint (realValue u) (Restriction.push hi η) z) =
    ∫ z in P.box,P.atPoint (realValue u) η z
  simp only [Piece.atPoint,ev_push]

theorem IsWedge.mono (hs : IsWedge h a C K q T₀ U Ω u S) (hi : D ≤ Ω) :
    IsWedge h a C K q T₀ U D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨W,hW,rfl⟩ := hs
  exact ⟨_,hW.mono hi,restrict_dd hi W⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
