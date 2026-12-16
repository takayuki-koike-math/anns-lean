module

public import ANNS.ChapterII.LocalDRRealFamily
public import ANNS.ChapterII.LocalDRPullSupported

/-! # ANNS II.3.65, II.3.73. Base change for coefficients in supported cohomology. -/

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


variable {Φ : Supports X} {Ψ : Supports Y} (h : Pulls f Φ Ψ)
    (hΦ : Φ.Enlarges) (hΨ : Ψ.Enlarges)

include ht in
theorem family_natural (q : ℕ) (x : (AbelianSupports.H Φ q).obj M) :
    familyComparison B r u Ψ hΨ q (supportedPull f h t q x) =
      φ.inducedSupport h q (familyComparison D p e Φ hΦ q x) := by
  let l := (AbelianSupports.H Φ q).mapIso e
  obtain ⟨y,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective l.hom).mp inferInstance).2 x
  have hh := ConcreteCategory.congr_hom
    (supportedPull_square f h φ.coefficient t e.hom u.hom ht q) y
  refine (congrArg (familyComparison B r u Ψ hΨ q) hh).trans ?_
  refine (family_section B r u Ψ hΨ q _).trans ?_
  refine (φ.supported_natural h p r hΦ hΨ q y).trans ?_
  exact congrArg (φ.inducedSupport h q) (family_section D p e Φ hΦ q y).symm

end ANNS.ChapterII.LocalDeRham.Diagram.Along
