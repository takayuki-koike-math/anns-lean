module

public import ANNS.ChapterIII.CrossingAxes

/-! # ANNS III.2.69. Simple normal crossings for all plane coordinate monomials including constants. -/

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

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Principal PlaneCusp Fractions

def weights (a b : ℕ) : Weil.Divisor plane := a • single (axisPrime 0) + b • single (axisPrime 1)

theorem coeff (a b : ℕ) (P : Weil.Component plane) :
    (weights a b).val P = (if P = axisPrime 0 then (a : ℤ) else 0) +
      if P = axisPrime 1 then (b : ℤ) else 0 := by
  change a • ((single (axisPrime 0)).val P) + b • ((single (axisPrime 1)).val P) = _
  rw [single_apply,single_apply]
  split <;> split <;> simp

theorem nonnegative (a b : ℕ) : Weil.Effective (weights a b) := by
  intro P
  rw [coeff]
  split <;> split <;> omega

def active (a b : ℕ) : Finset (Fin 2) :=
  Finset.univ.filter (fun j ↦ ![a,b] j ≠ 0)

theorem contributes (a b : ℕ) (P : Weil.Component plane) :
    (weights a b).val P ≠ 0 ↔ ∃ i ∈ active a b, P = axisPrime i := by
  rw [coeff]
  simp only [active,Fin.exists_fin_two,Finset.mem_filter,Finset.mem_univ,true_and,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  split <;> split <;> simp_all
  omega

theorem locus (a b : ℕ) : Weil.support (weights a b) = arrangement (active a b) := by
  ext z
  constructor
  · rintro ⟨P,hn,hz⟩
    obtain ⟨i,hi,rfl⟩ := (contributes a b P).mp hn
    exact ⟨i,hi,hz⟩
  rintro ⟨i,hi,hz⟩
  exact ⟨axisPrime i,(contributes a b _).mpr ⟨i,hi,rfl⟩,hz⟩

theorem snc (a b : ℕ) : HasSNC (weights a b) := by
  apply (snc_iff Node.A.manifold (nonnegative a b)).mpr
  constructor
  · rw [locus];exact coordinates_normal _
  intro P hp z hz
  obtain ⟨i,_,rfl⟩ := (contributes a b P).mp hp
  exact ⟨1,axis_smooth i z hz⟩

theorem monomial_snc (a b : ℕ) :
    HasSNC (Principal.divisor Node.A.manifold (liftUnit (monomial_regular a b))) := by
  rw [divisor_monomial]
  exact snc a b

theorem axes_snc : Simple Node.A.object (Node.axis 0 ∪ Node.axis 1) := by
  have h := (snc 1 1).2
  have e : active 1 1 = Finset.univ := by ext i; fin_cases i <;> simp [active]
  rw [locus,e] at h
  rw [axes_eq]
  exact h

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
