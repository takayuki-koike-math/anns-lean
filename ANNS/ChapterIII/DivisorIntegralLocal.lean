module

public import ANNS.ChapterIII.DivisorIntegralAdd

/-! # ANNS III.2.98. Single prime divisors and comparison on an arbitrary open set -/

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

variable {h a C K} {D : Divisor R} {F : Family h a C K ((n-1)*2)}

open scoped ComplexOrder

variable {T₀ U₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem single_iff (P : Component R) :
    IsDivisorIntegral h a C K (Principal.single P) T₀ ↔ IsIntegral h a C K P.val (n-1) T₀ := by
  constructor
  · rintro ⟨F,hf,rfl⟩
    rw [F.single P]
    exact hf.integral P (by simp [Principal.single_apply])
  intro ht
  obtain ⟨s,_,_⟩ := ht.formula
  obtain ⟨F,hf⟩ := active_of h a C K (Principal.single P) (by
    intro Q hq
    have : Q = P := by
      by_contra e
      exact hq (ite_eq_right e)
    subst Q
    exact ⟨s⟩)
  refine ⟨F,hf,?_⟩
  rw [F.single]
  exact (hf.integral P (by simp [Principal.single_apply])).unique ht

theorem compare_on {E : Divisor R} (ht : IsDivisorIntegral h a C K D T₀)
    (hu : IsDivisorIntegral h a C K E U₀)
    (he : ∀ P : Component R,(P.val ∩ A).Nonempty → D.val P = E.val P)
    (f : Test h a C K ((n-1)*2)) (hs : supp h a C f.val ⊆ A) : T₀ f = U₀ f := by
  obtain ⟨F,hf,rfl⟩ := ht
  obtain ⟨G,hg,rfl⟩ := hu
  obtain ⟨L,hd,hd',_⟩ := hf.common hg
  rw [hf.unique hd,hg.unique hd',L.total_apply,L.total_apply]
  apply tsum_congr
  intro P
  by_cases hp : (P.val ∩ A).Nonempty
  · rw [he P hp]
  have hz : L.term P f = 0 :=
    L.support P f (fun x hx ↦ field_off h a C f.val (fun e ↦ hp ⟨x,hx,hs e⟩))
  simp [hz]

theorem single_on (ht : IsDivisorIntegral h a C K D T₀) (P : Component R)
    (hu : IsIntegral h a C K P.val (n-1) U₀)
    (he : ∀ Q : Component R,(Q.val ∩ A).Nonempty → D.val Q ≠ 0 → Q = P)
    (f : Test h a C K ((n-1)*2)) (hs : supp h a C f.val ⊆ A) :
    T₀ f = (D.val P : ℂ) * U₀ f := by
  have hw := ((single_iff P).mpr hu).zsmul (D.val P)
  rw [compare_on ht hw _ f hs]
  · change D.val P • U₀ f = _
    exact zsmul_eq_mul _ _
  intro Q hq
  change D.val Q = D.val P • (Principal.single P).val Q
  rw [Principal.single_apply,zsmul_eq_mul,Int.cast_id]
  by_cases e : Q = P
  · rw [e,ite_eq_left rfl,mul_one]
  rw [ite_eq_right e,mul_zero]
  exact not_ne_iff.mp (fun h ↦ e (he Q hq h))

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
