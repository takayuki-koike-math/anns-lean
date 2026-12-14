module

public import ANNS.ChapterI.ContinuationLayers

/-! # Polarization recovers the full symmetric second-order coefficient from real covectors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.ScalarPrincipal
open SmoothFields SmoothPartials CoordinatePDE EllipticLocal

variable {n r : ℕ} {A : Coefficients n r 2} {x : Chart n} {U : Set (Chart n)}
    {f : Chart n → Fiber r}

def quadratic (Q : Fin n → Fin n → ℂ) (z w : Chart n) :=
  ∑ i,∑ j,Q i j * ((z i : ℂ) * (w j : ℂ))

def unit (i : Fin n) : Chart n := Pi.single i 1

theorem evaluate (Q : Fin n → Fin n → ℂ) (i j : Fin n) :
    quadratic Q (unit i) (unit j) = Q i j := by
  simp [quadratic,unit,Pi.single_apply,apply_ite Complex.ofReal,mul_ite]

theorem quadratic_add (Q : Fin n → Fin n → ℂ) (z w : Chart n) :
    quadratic Q (z+w) (z+w) = quadratic Q z z + quadratic Q w w +
      quadratic Q z w + quadratic Q w z := by
  simp only [quadratic,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.add_apply,Complex.ofReal_add]
    ring

theorem symbol_top (A : Coefficients n r 2) (x ξ : Chart n) (p q : Fin r) :
    symbolMatrix A x (realCovector ξ) p q = quadratic (topMatrix A x p q) ξ ξ := by
  rw [top_entries,layer_split A (fun w ↦ topWord 2 w ξ)]
  simpa [quadratic,topWord,realCovector] using
    contract A x p q (fun i j ↦ (ξ i : ℂ) * (ξ j : ℂ)) (fun _ _ ↦ mul_comm _ _)

theorem polarization (A : Coefficients n r 2) (x : Chart n) (p q : Fin r) (i j : Fin n) :
    topMatrix A x p q i j =
      (symbolMatrix A x (realCovector (unit i + unit j)) p q -
        symbolMatrix A x (realCovector (unit i)) p q -
        symbolMatrix A x (realCovector (unit j)) p q) / 2 := by
  simp only [symbol_top,quadratic_add,evaluate]
  rw [top_swap A x p q i j]
  ring

end ANNS.ScalarPrincipal
