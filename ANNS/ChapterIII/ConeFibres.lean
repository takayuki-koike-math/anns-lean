module

public import ANNS.ChapterIII.ConeCover

/-! # ANNS III.2.68. Surjectivity and the antipodal fibers of the quadratic parametrization -/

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

theorem onto : Function.Surjective π := by
  intro p
  obtain ⟨s,hs⟩ := Ramification.Square.onto (point p 0)
  change s ^ 2 = point p 0 at hs
  by_cases h : s = 0
  · have hx : point p 0 = 0 := hs.symm.trans (by rw [h]; ring)
    have hz := ((on_line p).mpr hx).2
    obtain ⟨t,ht⟩ := Ramification.Square.onto (point p 1)
    refine ⟨![0,t],Subtype.ext ((point_pi _).trans ?_)⟩
    change Φ ![0,t] = point p
    funext i
    fin_cases i
    · exact (zero_pow (by decide : 2 ≠ 0)).trans hx.symm
    · exact ht
    · exact (zero_mul t).trans hz.symm
  refine ⟨![s,point p 2 / s],Subtype.ext ((point_pi _).trans ?_)⟩
  change Φ ![s,point p 2 / s] = point p
  funext i
  fin_cases i
  · exact hs
  · change (point p 2 / s) ^ 2 = point p 1
    rw [div_pow,← relation p,← hs,mul_div_cancel_left₀ _ (pow_ne_zero _ h)]
  exact mul_div_cancel₀ _ h

theorem pi_eq {u v : H 2} : π u = π v ↔ u = v ∨ u = -v := by
  refine ⟨fun he ↦ ?_,by rintro (rfl|rfl); exact rfl; exact symmetry v⟩
  have e := congrArg point he
  rw [point_pi,point_pi] at e
  have x : u 0 ^ 2 = v 0 ^ 2 := congrFun e 0
  have y : u 1 ^ 2 = v 1 ^ 2 := congrFun e 1
  have z : u 0 * u 1 = v 0 * v 1 := congrFun e 2
  have eq (a b : H 2) (h : a 0 = b 0) (k : a 1 = b 1) : a = b := by
    funext i
    fin_cases i
    · exact h
    · exact k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp x with hx|hx <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with hy|hy
  · exact Or.inl (eq u v hx hy)
  · by_cases h : v 0 = 0
    · exact Or.inr (eq _ _ (by simpa [h] using hx) hy)
    rw [hx] at z
    exact Or.inl (eq _ _ hx (mul_left_cancel₀ h z))
  · by_cases h : v 1 = 0
    · exact Or.inr (eq _ _ hx (by simpa [h] using hy))
    rw [hy] at z
    exact Or.inl (eq _ _ (mul_right_cancel₀ h z) hy)
  exact Or.inr (eq _ _ hx hy)

theorem pi_zero (w : H 2) : π w = vertex ↔ w = 0 := by
  rw [← vertex_zero,pi_eq,neg_zero,or_self]

theorem fibre (w : H 2) : π ⁻¹' {π w} = {w,-w} := Set.ext fun _ ↦ pi_eq

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
