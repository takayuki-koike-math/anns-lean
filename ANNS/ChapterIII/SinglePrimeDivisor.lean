module

public import ANNS.ChapterIII.PrimeExtension

/-! # ANNS III.2.64. A single prime divisor and a reducedness test at one point -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

def single (P : PrimeSet R) : Weil.Divisor R :=
  ⟨fun Q ↦ if Q = P then 1 else 0,fun _ ↦
    ⟨Set.univ,univ_mem,(finite_singleton P).subset (fun Q hQ ↦ by
      by_contra e
      exact hQ.1 (ite_eq_right e))⟩⟩

theorem single_apply (P Q : PrimeSet R) :
    (single P).val Q = if Q = P then 1 else 0 := rfl

theorem single_component (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (P : PrimeSet R) (he : P.val = zeros F) :
    zeroDivisor h hf = amount F P • single P := by
  apply Weil.ext
  intro Q
  change amount F Q = amount F P • ((single P).val Q)
  rw [single_apply,zsmul_eq_mul]
  by_cases e : Q = P
  · rw [ite_eq_left e,e,mul_one,Int.cast_id]
  rw [ite_eq_right e,mul_zero]
  by_contra hn
  exact e (prime_eq h (by rw [he];exact (amount_ne h hf Q).mp hn))

theorem prime_germ_order (h : IsComplexManifold R) (P : PrimeSet R)
    (he : P.val = zeros F) (hp : Prime (F.germ x)) : exponent P.val F = 1 := by
  obtain ⟨_,hd,_⟩ := (corollary_2_5 h).2 x
  have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hl : LiesOn P (F.germ x) := by
    rw [LiesOn,he,zeros_ideal (example_2_31_i h)]
    exact hi.radical.le
  rw [← prime_order (hyper h P) P.property.2.1 F (point_mem hp hl) hp hl]
  have hd : emultiplicity (F.germ x) (F.germ x) = ↑(1 : ℕ) := by
    refine emultiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]) ?_
    rw [pow_succ,pow_one]
    intro h'
    exact hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).mp
      (show F.germ x * F.germ x ∣ F.germ x * 1 by rw [mul_one];exact h')))
  simpa using hd

theorem zeroDivisor_single (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (P : PrimeSet R) (he : P.val = zeros F) (hp : Prime (F.germ x)) :
    zeroDivisor h hf = single P := by
  rw [single_component h hf P he,amount,prime_germ_order h P he hp]
  simp

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
