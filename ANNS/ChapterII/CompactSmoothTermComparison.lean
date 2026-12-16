module

public import ANNS.ChapterII.SmoothTermComparison
public import ANNS.ChapterII.AcyclicSupports

/-! # ANNS II.3.73. Compactly supported comparison from termwise smooth module structures and local primitives -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

open SheafModules FunctionRegularity
open scoped ContDiff Manifold
attribute [local instance] lemma_3_69

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : TopCat.{u}) [ChartedSpace H X]
  [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]
  (B : Subring ℂ)


variable {A : SheafOfModules.{u} (localValues X B).sheaf} {K L : CochainComplex (SheafOfModules.{u} (localValues X B).sheaf) ℕ}
    {a : A ⟶ K.X 0} {b : A ⟶ L.X 0}

theorem smooth_term_compact_acyclic (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a) :
    IsAcyclicResolution (gamma (localValues X B).sheaf (Supports.compact X)) K a := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  refine ⟨(mono_iff_injective_stalkMap a).mpr h.mono,local_resolution_first _ h,
    local_resolution_exact _ h,?_⟩
  intro n
  obtain ⟨M,⟨e⟩⟩ := h.terms n
  exact proposition_3_70_ii _ _ Supports.compact_enlarges
    (soft_of_iso _ e (soft_restrict _ _ M (example_3_64_smooth I X M).2.1))

def example_3_73_sheaf (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a) (q : ℕ) :
    (compactCohomology (localValues X B).sheaf q).obj A ≅
      (((gamma (localValues X B).sheaf (Supports.compact X)).mapHomologicalComplex _).obj K).homology q :=
  proposition_3_49 _ (smooth_term_compact_acyclic I X B h) q

def example_3_73_pair (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a)
    (k : LocalResolution (localValues X B).sheaf (localToSmooth I X B) L b) (q : ℕ) :
    (((gamma (localValues X B).sheaf (Supports.compact X)).mapHomologicalComplex _).obj K).homology q ≅
    (((gamma (localValues X B).sheaf (Supports.compact X)).mapHomologicalComplex _).obj L).homology q :=
  (example_3_73_sheaf I X B h q).symm ≪≫ example_3_73_sheaf I X B k q

theorem example_3_73_map (h : LocalResolution (localValues X B).sheaf (localToSmooth I X B) K a)
    (k : LocalResolution (localValues X B).sheaf (localToSmooth I X B) L b) (φ : K ⟶ L)
    (hφ : a ≫ φ.f 0 = b) (q : ℕ) :
    (example_3_73_pair I X B h k q).hom =
      HomologicalComplex.homologyMap (((gamma (localValues X B).sheaf (Supports.compact X)).mapHomologicalComplex _).map φ) q := by
  have e := proposition_3_49_naturality (gamma (localValues X B).sheaf (Supports.compact X)) (smooth_term_compact_acyclic I X B h)
    (smooth_term_compact_acyclic I X B k) φ (𝟙 A) (by simpa using hφ) q
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at e
  apply (cancel_epi (example_3_73_sheaf I X B h q).hom).mp
  unfold example_3_73_pair
  rw [Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
  exact e

end ANNS.ChapterII
