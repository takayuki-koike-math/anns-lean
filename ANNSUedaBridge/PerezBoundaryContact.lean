module

public import ANNS.ChapterIII.PerezQuadraticDisc
public import ANNSUedaBridge.PerezComparison265

/-! # ANNS III.3.24. Boundary contact at real quadratic angles -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

variable {f : OpenPartialHomeomorph ℂ ℂ} {U : Set ℂ} {θ : ℝ}

/-- Keep the external angle and the parametrization together. -/
theorem quadratic_disc
    (a : Admissible f U) (q : RealQuadratic θ) (d : deriv f 0 = multiplier θ) :
    ∃ φ R K, QuadraticDisc f θ U φ R K :=
  quadratic_disc_of_comparison265 comparison_265 a q d

/-- III.3.24. The closure of the maximal disc itself meets the boundary. -/
theorem proposition_3_24
    (a : Admissible f U) (q : RealQuadratic θ) (d : deriv f 0 = multiplier θ) :
    ∃ φ R, ContactDisc f θ U φ R ∧ SiegelDisc.Largest f (multiplier θ) U φ (ENNReal.ofReal R) ∧
      (closure (φ '' ball 0 R) ∩ frontier U).Nonempty ∧
      SiegelCompactum f (fill (closure (φ '' ball 0 R))) ∧
      fill (closure (φ '' ball 0 R)) ⊆ closure U ∧
      (fill (closure (φ '' ball 0 R)) ∩ frontier U).Nonempty :=
  proposition_3_24_of_comparison265 comparison_265 a q d

end ANNS.ChapterIII.Dynamics.Perez
