module

public import ANNS.ChapterIII.DivisorMeasures

/-! # ANNS III.2.98. Only prime divisors with a nonzero coefficient need to admit an integration source -/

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

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

variable {h a C K}

def Active (D : Divisor R) (F : Family h a C K ((n-1) * 2)) : Prop :=
  ∀ P : Component R, IsIntegral h a C K P.val (n-1) (F.term P) ∨
    D.val P = 0 ∧ F.term P = 0

theorem Terms.active {F : Family h a C K ((n-1)*2)} (hf : Terms h a C K F) (D : Divisor R) :
    Active D F := fun P ↦ Or.inl (hf P)

theorem active_of (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) (D : Divisor R)
    (hs : ∀ P : Component R,D.val P ≠ 0 → Nonempty (Source R P.val)) :
    ∃ F : Family h a C K ((n-1)*2),Active D F := by
  have he (P : Component R) : ∃ T₀ : StrongDual ℂ (Test h a C K ((n-1)*2)),
      IsIntegral h a C K P.val (n-1) T₀ ∨ D.val P = 0 ∧ T₀ = 0 := by
    by_cases hp : D.val P = 0
    · exact ⟨0,Or.inr ⟨hp,rfl⟩⟩
    obtain ⟨u,hu,_⟩ := of_source h a C K (hs P hp).some P.property.1
      (prime_dimension h a P).2 (Nat.sub_le n 1)
    exact ⟨u,Or.inl hu⟩
  choose T hT using he
  refine ⟨⟨T,?_⟩,hT⟩
  intro P
  rcases hT P with hp|hp
  · exact hp.support
  rw [hp.2]
  exact fun _ _ ↦ rfl

variable {D : Divisor R} {F G : Family h a C K ((n-1)*2)}

theorem Active.integral (hf : Active D F) (P : Component R) (hp : D.val P ≠ 0) :
    IsIntegral h a C K P.val (n-1) (F.term P) :=
  (hf P).resolve_right (fun he ↦ hp he.1)

theorem Active.unique (hf : Active D F) (hg : Active D G) : F.total D = G.total D := by
  apply ContinuousLinearMap.ext
  intro f
  rw [F.total_apply,G.total_apply]
  apply tsum_congr
  intro P
  by_cases hp : D.val P = 0
  · simp [hp]
  rw [(hf.integral P hp).unique (hg.integral P hp)]

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
