module

public import ANNS.ChapterIII.MarkedThresholdSubface

/-! # ANNS III.2.71–72. Arithmetic and divisibility of labelled monomial ideals, allowing empty labels -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]
variable {v t : ι → ℕ} {h : Boundary D} {N : FiniteIdeal R}

theorem single_zero (h : Boundary D) : single h 0 = 1 := by
  apply FiniteIdeal.ext
  intro x
  rw [stalk,FiniteIdeal.one_at]
  simp [term]

theorem single_add (h : Boundary D) (u v : ι → ℕ) :
    single h (u+v) = single h u * single h v := by
  apply FiniteIdeal.ext
  intro x
  rw [FiniteIdeal.mul_at,stalk,stalk,stalk]
  simp only [term,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem single_smul (h : Boundary D) (n : ℕ) (u : ι → ℕ) :
    single h (n • u) = single h u ^ n := by
  induction n with
  | zero => rw [zero_smul,single_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,single_add,ih,pow_succ]

theorem single_congr (e : ∀ i, (D i).Nonempty → u i = v i) : single h u = single h v := by
  apply FiniteIdeal.ext
  intro x
  rw [stalk,stalk]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hx : x ∈ D i
  · rw [e i ⟨x,hx⟩]
  rw [h.unit_iff.mpr hx,← Ideal.one_eq_top,one_pow,one_pow]

theorem exponents (a : single h u ≤ single h v) (i : ι) (e : (D i).Nonempty) : v i ≤ u i := by
  obtain ⟨x,f⟩ := isolated h e
  have l : x ∈ locus (single h v).ideal (v i) :=
    (test h v x _).mpr (by simp [f])
  have w := (test h u x _).mp (FiniteIdeal.loci a _ l)
  simpa [f] using w

theorem single_sub (h : Boundary D) (e : ∀ i, (D i).Nonempty → v i ≤ u i) :
    single h u = single h v * single h (u-v) := by
  rw [← single_add]
  apply single_congr
  intro i hi
  exact (Nat.add_sub_of_le (e i hi)).symm

theorem le_iff : single h u ≤ single h v ↔ ∀ i, (D i).Nonempty → v i ≤ u i := by
  refine ⟨exponents,fun e => ?_⟩
  rw [single_sub h e]
  intro x
  rw [FiniteIdeal.mul_at]
  exact Ideal.mul_le_left

theorem quotient (a : single h u = single h v * N) : N = single h (u-v) := by
  have e : single h u ≤ single h v := by
    rw [a]
    intro x
    rw [FiniteIdeal.mul_at]
    exact Ideal.mul_le_left
  exact FiniteIdeal.cancel (invertible h v) (a.symm.trans (single_sub h (exponents e)))


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
