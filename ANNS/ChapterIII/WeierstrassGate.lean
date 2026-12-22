module

public import ANNS.ChapterIII.WeierstrassShiftedNorm
public import ANNS.ChapterIII.WeierstrassPatchExtension

/-! # Extending a local complex root test to a global real polynomial family

Extend the real and imaginary parts of the lower coefficients separately.
The leading coefficient stays fixed, and the real root test agrees on a
single neighborhood of the base point for every value of the line parameter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Polynomial Filter Topology ANNS.RootContinuity
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k n : ℕ}

private theorem shiftedSum_patch {u : Fin n → Base k → ℝ} (hu : ∀ i, Patch (u i))
    (c : ℝ) (l : ℕ) :
    Patch (fun y => (shiftedSum c (fun i => u i y)).coeff l) := by
  simp only [shiftedSum,finsetSum_coeff,coeff_C_mul]
  let H (i : Fin n) (y : Base k) := u i y * ((X - C c)^i.val).coeff l
  have hh (i : Fin n) : Patch (H i) :=
    (hu i).mul (g := fun _ => ((X - C c)^i.val).coeff l) (Patch.const _)
  exact Patch.sum Finset.univ (f := H) (fun i _ => hh i)

private theorem square_patch (p : Base k → Polynomial ℝ)
    (hp : ∀ l, Patch (fun y => (p y).coeff l)) (l : ℕ) :
    Patch (fun y => (p y ^ 2).coeff l) := by
  simp only [pow_two,coeff_mul]
  exact Patch.sum _ (f := fun (ij : ℕ × ℕ) y => (p y).coeff ij.1 * (p y).coeff ij.2)
    (fun ij _ => (hp ij.1).mul (hp ij.2))

theorem gate {x : Base k} {a : Base k → Fin n → ℂ}
    (ha : ∀ i, AnalyticAt ℝ (fun y => a y i) x) (c : ℝ) :
    ∃ P : Base k → Polynomial ℝ,
      (∀ y, (P y).Monic ∧ (P y).natDegree = 2*n) ∧
      (∀ l, Patch (fun y => (P y).coeff l)) ∧
      ∀ᶠ y in 𝓝 x, ∀ t : ℝ, (P y).eval t = 0 ↔
        (coefficientPolynomial (a y)).val.eval (↑(t-c) : ℂ) = 0 := by
  have hre (i : Fin n) : AnalyticAt ℝ (fun y => (a y i).re) x :=
    (Complex.reCLM.analyticAt _).comp (ha i)
  have him (i : Fin n) : AnalyticAt ℝ (fun y => (a y i).im) x :=
    (Complex.imCLM.analyticAt _).comp (ha i)
  choose u hu eu using fun i => patch_extension (hre i)
  choose v hv ev using fun i => patch_extension (him i)
  refine ⟨fun y => shiftedNorm c (fun i => u i y) (fun i => v i y),
    fun y => shifted_monic c (fun i => u i y) (fun i => v i y),?_,?_⟩
  · let p (y : Base k) := (X - C c)^n + shiftedSum c (fun i => u i y)
    let q (y : Base k) := shiftedSum c (fun i => v i y)
    have hp (l : ℕ) : Patch (fun y => (p y).coeff l) := by
      simp only [p,coeff_add]
      exact (Patch.const (((X - C c)^n).coeff l)).add (shiftedSum_patch hu c l)
    intro l
    change Patch (fun y => (p y ^ 2 + q y ^ 2).coeff l)
    simp only [coeff_add]
    exact (square_patch p hp l).add (square_patch q (shiftedSum_patch hv c) l)
  filter_upwards [eventually_all.mpr eu,eventually_all.mpr ev] with y hy hy'
  intro t
  have e : (fun i => u i y) = (fun i => (a y i).re) := funext hy
  have e' : (fun i => v i y) = (fun i => (a y i).im) := funext hy'
  simpa only [e,e'] using shifted_zero c t (a y)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
