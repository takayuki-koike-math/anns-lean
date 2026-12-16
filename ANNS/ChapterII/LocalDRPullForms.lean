module

public import ANNS.ChapterII.LocalDRPullCoefficients
public import ANNS.ChapterII.FamilyModel

/-! # ANNS II.3.65, II.3.73. Support estimates and induced morphisms on the two concrete complexes. -/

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

variable (φ : Along f D B)


def onSections (n : ℕ) : (D.P n).obj ⊤ →ₗ[ℂ] (B.P n).obj ⊤ := φ.onOpen n ⊤

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]
    [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] in
theorem comm_top (n : ℕ) (s : (D.P n).obj ⊤) :
    φ.onSections (n+1) (D.δ n s) = B.δ n (φ.onSections n s) :=
  φ.comm n ⊤ s

def induced (q : ℕ) : D.Cohomology q →ₗ[ℂ] B.Cohomology q :=
  NonnegativeCohomology.cohomologyMap D.δ D.sq B.δ B.sq φ.onSections φ.comm_top q

theorem support (n : ℕ) (s : (D.P n).obj ⊤) :
    (B.w n).support (φ.onSections n s) ⊆ f ⁻¹' (D.w n).support s := by
  let K := (D.w n).support s
  let U : Opens X := ⟨Kᶜ,((D.w n).support_closed s).isOpen_compl⟩
  have he : (D.P n).restriction U ⊤ le_top s = 0 :=
    ((D.w n).supported_iff s K ((D.w n).support_closed s)).mp Set.Subset.rfl
  have e := (φ.res n (le_top : U ≤ ⊤) s).symm
  rw [he,map_zero] at e
  exact ((B.w n).supported_iff (φ.onSections n s) (f ⁻¹' K)
    (((D.w n).support_closed s).preimage f.hom.continuous)).mpr e

variable {Φ : Supports X} {Ψ : Supports Y} (h : AbelianSupports.Pulls f Φ Ψ)

def onSupport (n : ℕ) : D.Term Φ n →ₗ[ℂ] B.Term Ψ n where
  toFun s := ⟨φ.onSections n s.val,
    Ψ.smaller (h (K := (D.w n).support s.val) s.property)
      (φ.support n s.val) ((B.w n).support_closed _)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem comm_support (n : ℕ) (s : D.Term Φ n) :
    φ.onSupport h (n+1) (D.δs Φ n s) = B.δs Ψ n (φ.onSupport h n s) :=
  Subtype.ext (φ.comm_top n s.val)

def inducedSupport (q : ℕ) : D.HsModel Φ q →ₗ[ℂ] B.HsModel Ψ q :=
  NonnegativeCohomology.cohomologyMap (D.δs Φ) (D.sqs Φ) (B.δs Ψ) (B.sqs Ψ)
    (φ.onSupport h) (φ.comm_support h) q

end ANNS.ChapterII.LocalDeRham.Diagram.Along
