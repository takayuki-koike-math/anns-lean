module

public import ANNS.ChapterIII.ConeIrreducible

/-! # ANNS III.2.68. The vertex is singular by failure of unique factorization in its local domain -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

theorem not_divides : ¬ x₀ ∣ germ (π 0) 2 := by
  rintro ⟨u,hu⟩
  let := ((corollary_2_5 Node.A.manifold).2 (0 : H 2)).2.1
  have he : s*t = s^2 * ρ u :=
    (z_mul 0).symm.trans ((congrArg ρ hu).trans ((map_mul ρ _ _).trans
      (congrArg (· * ρ u) (x_sq 0))))
  rw [pow_two,mul_assoc] at he
  have ht := mul_left_cancel₀ prime_s.ne_zero he
  exact Node.other (by decide : (1 : Fin 2) ≠ 0) (Ideal.mem_span_singleton.mpr ⟨ρ u,ht⟩)

theorem not_prime : ¬ Prime x₀ := by
  intro hp
  have hd : x₀ ∣ germ (π 0) 2 ^ 2 := ⟨_,(germ_relation _).symm⟩
  rw [pow_two] at hd
  exact not_divides ((hp.dvd_or_dvd hd).elim id id)

theorem non_factorial : ¬ UniqueFactorizationMonoid B := by
  let := domain (π 0)
  intro h
  exact not_prime (irreducible_iff_prime.mp x_irreducible)

theorem singular_vertex : SingularAt X vertex := by
  rw [← vertex_zero]
  rintro ⟨_,h⟩
  obtain ⟨a,_⟩ := h.patch
  exact non_factorial a.factorial

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
