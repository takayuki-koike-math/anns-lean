module

public import ANNS.ChapterIII.ProjectionMinor

/-! # ANNS III.2.99. Compatibility of the actual exterior-algebra action of III.1.5 with the slicing normalization -/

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

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

variable (β : H n ≃L[ℂ] ℂ × H p)

open Matrix Positivity OneOne
open scoped Matrix ComplexConjugate ENNReal
variable (b : Fin 1 ⊕ Fin p ≃ Fin n)

open Bidegree.MeasureCoefficients
variable {Ω : Opens (H n)}

theorem projection_density (A : Mat n) :
    wedgeCoeff b singleRow A (projRows β) =
      ((factor β : ℝ) : ℂ) * Positivity.value A (dir β) := by
  rw [wedgeCoeff, factor_det β b,← Complex.mul_conj]
  simp only [Positivity.value,projection_minor,Finset.mul_sum,map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

abbrev CoeffCurrent (Ω : Opens (H n)) := Bidegree.Field (Bidegree.Current Ω) n

def rowAction (S : CoeffCurrent Ω) (φ : Bidegree.Test Ω) :=
  Bidegree.action Ω S (Bidegree.rowTest (A := fun _ ↦ projRows β)
    (fun _ _ ↦ contDiffOn_const) φ)

theorem rowAction_smul (t : ℂ) (S : CoeffCurrent Ω) (φ : Bidegree.Test Ω) :
    rowAction β (t • S) φ = t * rowAction β S φ := by
  rw [rowAction,rowAction,map_smul,LinearMap.smul_apply,smul_eq_mul]

include b in
theorem rowAction_matrix (P : Matrix11 Ω) (φ : Bidegree.Test Ω) :
    rowAction β (Bidegree.matrixCurrent singleRow P) φ =
      ((factor β : ℝ) : ℂ) * Positivity.value (matrixOf P φ) (dir β) := by
  rw [rowAction,Bidegree.action_rows b,constant_wedge,projection_density]

theorem projection_exists (β : H n ≃L[ℂ] ℂ × H p) :
    Nonempty (Fin 1 ⊕ Fin p ≃ Fin n) := by
  have he := β.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at he
  exact ⟨Fintype.equivOfCardEq (by
    simpa [H,Module.finrank_pi] using he.symm)⟩

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
