import ANNS.ChapterII.ThreeArcsLogarithm

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open OrderedCech.ThreeArcs AnnularExponential
attribute [local instance] has_ext

variable {ι : Type} {W : ι → Opens X} (r : Refinement V W) (hw : iSup W = ⊤)

-- On any refinement the nonzero obstruction for the coordinate is represented by (−1,0,0).
include hw in
example : exponentialClass r coordinate = onH (GX X ℤ).obj r 1 (cls (-1) 0 0) ∧
    exponentialClass r coordinate ≠ 0 :=
  ⟨coordinate_representative r hw, coordinate_nonzero r hw⟩

-- The same Čech representative tests every nowhere-vanishing holomorphic function.
include hw in
example (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain) (hn : ∀ z ∈ domain, f z ≠ 0) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F domain ∧ ∀ z ∈ domain, Complex.exp (F z) = f z) ↔
      exponentialClass r (unitOfFunction f hf hn) = 0 :=
  logarithm_iff_cech r hw f hf hn
