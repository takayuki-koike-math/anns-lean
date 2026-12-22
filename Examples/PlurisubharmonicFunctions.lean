import ANNS.ChapterIII.PlurisubharmonicFunctions

open scoped ComplexOrder
open ANNS.ChapterIII ComplexTangent Plurisubharmonic

example {n : ℕ} {U : Set (H n)} {f : H n → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    Psh U (Plane.ofReal f) ↔ ∀ x ∈ U, (Levi.hessian (Hypersurface.lift f) x).PosSemidef :=
  proposition_2_81 hU hf

example {U : Set ℂ} {f g : ℂ → WithBot ℝ} (hU : IsOpen U) (hf : Psh U f) (hg : Psh U g) :
    Psh U (f ⊔ g) := hf.max hg hU
