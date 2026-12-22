module

public import ANNS.ChapterIII.CycleTransport

/-! # ANNS III.2.100. Transport of weighted integration and its complex Hessian on a common chart overlap -/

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

theorem IsWeighted.change_chart (H : Overlap h a q q' Ω D) (H' : Overlap h a q q' U V)
    (hs : IsWeighted h a C K q T₀ U Ω (v ∘ toChart h a q q') S)
    (ht : IsWeighted h a C K q' T₀ V D v T) (hd : Descent V v G) :
    S = pullCurrent H.transition T := by
  obtain ⟨P,hP,h₀,rfl⟩ := hs
  obtain ⟨Q,hQ,h₁,rfl⟩ := ht
  have d := hd.comp H'.transition
  apply action_ext
  intro φ w
  let η := φ ⊗ₜ[ℂ] w
  rw [pullCurrent_action,Family.weighted_action,Family.weighted_action]
  apply tendsto_nhds_unique (P.weighted_limit d hP.inside h₀ η)
  refine (Q.weighted_limit hd hQ.inside h₁ (pullTest H.transition.symm η)).congr'
    (Eventually.of_forall fun j ↦ ?_)
  dsimp only
  rw [Q.multiply_weight _ ((hd.differentiable j).mono hQ.sub),
    P.multiply_weight _ ((d.differentiable j).mono hP.sub),
    ← hP.transport hQ H,multiply_pull H.transition _ ((d.differentiable j).mono hP.sub),
    pullTest_cancel H.transition]

theorem IsWedge.change_chart (H : Overlap h a q q' Ω D) (H' : Overlap h a q q' U V)
    (hs : IsWedge h a C K q T₀ U Ω (v ∘ toChart h a q q') S)
    (ht : IsWedge h a C K q' T₀ V D v T) (hd : Descent V v G) :
    S = pullCurrent H.transition T := by
  obtain ⟨_,hS,rfl⟩ := hs
  obtain ⟨_,hT,rfl⟩ := ht
  rw [hS.change_chart H H' hT hd,dd_pull]

theorem IsWedge.glued (H : Overlap h a q q' Ω D) (H' : Overlap h a q q' U V)
    (hs : IsWedge h a C K q T₀ U Ω u S)
    (ht : IsWedge h a C K q' T₀ V D v T) (hd : Descent V v G)
    (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p) (hu : Potential U u) (hv : Potential V v)
    (he : PotentialCurrent.current U u =
      pullCurrent H'.transition (PotentialCurrent.current V v)) :
    S = pullCurrent H.transition T := by
  rw [PotentialCurrent.change_chart H'.transition hv] at he
  exact (hs.independent h₀ hp (hv.transport H'.transition) hu he.symm).change_chart H H' ht hd

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
