module

public import ANNS.ChapterII.LocalDRRealExt
public import ANNS.ChapterII.LocalDRPullOrdinary

/-! # ANNS II.3.65, II.3.73. Naturality under an arbitrary compatible identification of coefficient sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram.Along

open FunctionRegularity SheafModules
open OrderedCech (AbSheaf)
open OrderedCech.Comparison
open OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold
open HomologicalComplex ResolutionCycles
attribute [local instance] OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69
attribute [local instance] BaseMap.additive BaseMap.left BaseMap.right

variable {E F : Type} {X Y : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    {D : Diagram E X} {B : Diagram F Y} {f : Y ⟶ X}

open Realized SheafModules.AbelianSupports
attribute [local instance] OrderedCech.has_ext
variable (φ : Along f D B) {M : AbSheaf X} {N : AbSheaf Y} (e : D.flat ≅ M) (u : B.flat ≅ N)
    (t : M ⟶ (push f).obj N) (ht : e.hom ≫ t = φ.coefficient ≫ (push f).map u.hom)
    (p : D.Primitives) (r : B.Primitives)


include ht in
theorem ext_natural (q : ℕ) (x : OrderedCech.Comparison.Hs M q) :
    extComparison B r u q (pullSheaf f t q x) =
      φ.induced q (extComparison D p e q x) := by
  obtain ⟨y,rfl⟩ := (Underlying.via D.H0 e q).surjective x
  let z := (ordinary_comparison (Coeff X) ⊤ q).hom.app D.H0 y
  have he : Underlying.via D.H0 e q y =
      Sheaf.H.map e.hom q ((toExt X q).hom.app D.flat z) :=
    congrArg (Sheaf.H.map e.hom q) (ext_comparison (Coeff X) D.H0 q y).symm
  let w := ordinaryPull f φ.coefficient q z
  have hh : pullSheaf f t q (Underlying.via D.H0 e q y) =
      Sheaf.H.map u.hom q ((toExt Y q).hom.app B.flat w) := by
    rw [he,pullSheaf_square f φ.coefficient t e.hom u.hom ht]
    exact congrArg (Sheaf.H.map u.hom q) (pull_ext f φ.coefficient q z).symm
  refine (congrArg (extComparison B r u q) hh).trans ?_
  refine (ext_section B r u q w).trans ?_
  refine (φ.ordinary_natural p r q z).trans ?_
  exact congrArg (φ.induced q)
    ((ordinary_compare D p q y).trans (ext_input D p e q y).symm)

end ANNS.ChapterII.LocalDeRham.Diagram.Along
