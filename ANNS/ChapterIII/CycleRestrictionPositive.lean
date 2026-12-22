module

public import ANNS.ChapterIII.CycleWeight

/-! # ANNS III.2.100. Closedness, reality and positivity on all smooth row tests across the singularities -/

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

structure ClosedRestriction (p : ℕ) (S : Field (Current Ω) n) : Prop where
  type : S ∈ forms (Current Ω) n (n-p+1) (n-p+1)
  closed : d (currentDirection Ω) S = 0
  real : barField (barCurrent Ω) S = S
  positive : NonnegativeTests (p-1) S

variable {h a C K q T₀}

theorem IsWedge.positive (hs : IsWedge h a C K q T₀ U Ω u S)
    (ht : IsIntegral h a C K A p T₀) (hp : 0 < p) (hd : Descent U u G) :
    ClosedRestriction p S := by
  obtain ⟨_,⟨Q,hQ,h₀,rfl⟩,rfl⟩ := hs
  exact ⟨Q.wedge_type Ω h₀,Q.wedge_closed Ω h₀,Q.wedge_real Ω h₀,
    Q.wedge_positive hp (hQ.stokes ht hp) hQ.sub hd hQ.inside h₀⟩

theorem IsWedge.smooth_limit (hs : IsWedge h a C K q T₀ U Ω u S)
    (ht : IsIntegral h a C K A p T₀) (hp : 0 < p) (hd : Descent U u G) (hi : Ω ≤ U)
    (η : Field (Bidegree.Test Ω) n) (f : ℕ → Test h a C K (p*2))
    (hf : ∀ j,Extension h a C K q
      (Frame.multiply (smoothForm ((hd.differentiable j).mono hi)) η) (f j)) :
    Tendsto (fun j ↦ T₀ (f j)) atTop (𝓝 (action Ω S η)) := by
  obtain ⟨_,⟨Q,hQ,h₀,rfl⟩,rfl⟩ := hs
  exact (Q.smooth_limit (hQ.stokes ht hp) hi hd hQ.inside h₀ η).congr'
    (Eventually.of_forall fun j ↦ hQ.value _ _ (hf j))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
