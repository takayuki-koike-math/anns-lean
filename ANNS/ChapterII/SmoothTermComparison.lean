module

public import ANNS.ChapterII.LocalResolutionComparison

/-! # ANNS II.3.65. Comparison from termwise smooth module structures and local primitives -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

open SheafModules FunctionRegularity
open scoped ContDiff Manifold
attribute [local instance] ANNS.ChapterII.sections_additive

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : TopCat.{u}) [ChartedSpace H X]
  [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]
  (B : Subring ℂ)


variable {A : SheafOfModules.{u} (localValues X B).sheaf} {K L : CochainComplex (SheafOfModules.{u} (localValues X B).sheaf) ℕ}
    {a : A ⟶ K.X 0} {b : A ⟶ L.X 0}

theorem smooth_term_acyclic (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a) :
    IsAcyclicResolution (SheafOfModules.evaluation.{u} (localValues X B).sheaf (op ⊤)) K a := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  exact local_resolution_acyclic _ h (example_3_64_smooth I X (Regular (smoothFunctions I X).sheaf)).2.1

def example_3_65_sheaf (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a) (q : ℕ) :
    (sheafCohomology X (localValues X B).sheaf ⊤ q).obj A ≅
      (((SheafOfModules.evaluation.{u} (localValues X B).sheaf (op ⊤)).mapHomologicalComplex _).obj K).homology q :=
  proposition_3_49 _ (smooth_term_acyclic I X B h) q

def example_3_65_pair (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a)
    (k : LocalResolution (localValues X B).sheaf (localToSmooth I X B) L b) (q : ℕ) :
    (((SheafOfModules.evaluation.{u} (localValues X B).sheaf (op ⊤)).mapHomologicalComplex _).obj K).homology q ≅
    (((SheafOfModules.evaluation.{u} (localValues X B).sheaf (op ⊤)).mapHomologicalComplex _).obj L).homology q :=
  (example_3_65_sheaf I X B h q).symm ≪≫ example_3_65_sheaf I X B k q

theorem example_3_65_map (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a)
    (k : LocalResolution (localValues X B).sheaf (localToSmooth I X B) L b) (φ : K ⟶ L)
    (hφ : a ≫ φ.f 0 = b) (q : ℕ) :
    (example_3_65_pair I X B h k q).hom =
      HomologicalComplex.homologyMap (((SheafOfModules.evaluation.{u} (localValues X B).sheaf (op ⊤)).mapHomologicalComplex _).map φ) q := by
  have e := proposition_3_49_naturality (SheafOfModules.evaluation.{u} (localValues X B).sheaf (op ⊤)) (smooth_term_acyclic I X B h)
    (smooth_term_acyclic I X B k) φ (𝟙 A) (by simpa using hφ) q
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at e
  apply (cancel_epi (example_3_65_sheaf I X B h q).hom).mp
  unfold example_3_65_pair
  rw [Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
  exact e

end ANNS.ChapterII
