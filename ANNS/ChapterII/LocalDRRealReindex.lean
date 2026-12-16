module

public import ANNS.ChapterII.LocalDRRealClasses

/-! # ANNS II.3.65, II.3.73. Change the augmentation by an isomorphism of coefficient sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Realized

open OrderedCech (AbSheaf)
open HomologicalComplex ResolutionCycles SheafModules NonnegativeCohomology
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough
variable {X Y : TopCat.{0}}
    {K : CochainComplex (AbSheaf X) ℕ} {L : CochainComplex (AbSheaf Y) ℕ}
    {A : AbSheaf X} {B : AbSheaf Y} {a : A ⟶ K.X 0} {b : B ⟶ L.X 0}
    {T : AbSheaf X ⥤ AddCommGrpCat.{0}} [T.Additive] [PreservesFiniteLimits T]
    {U : AbSheaf Y ⥤ AddCommGrpCat.{0}} [U.Additive] [PreservesFiniteLimits U]
    (h : IsAcyclicResolution T K a) (k : IsAcyclicResolution U L b)
    {C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    {δ : ∀ n, C n →ₗ[ℂ] C (n+1)} (sq : ∀ n x, δ (n+1) (δ n x) = 0)

open DerivedSquare (cycleIso classIso)
open MayerVietoris (cocycleClass)
open ResolutionSign (canonical)
attribute [local instance] ResolutionRow.identityForget ResolutionRow.identityAdditive
  ResolutionRow.identityHomology
variable (i : applied forgetℂ (complex δ sq) ≅ applied T K)

variable {M : AbSheaf X} (e : A ≅ M)
include h


omit [PreservesFiniteLimits T] in
theorem reindex : IsAcyclicResolution T K (e.inv ≫ a) := by
  have : Mono a := h.mono
  exact ⟨inferInstance, h.first.transport e.symm (Iso.refl _) (Iso.refl _)
    (by simp) (by simp),h.exact,h.acyclic⟩

theorem reindex_hom (q : ℕ) :
    (T.rightDerived q).map e.hom ≫ (canonical T (reindex h e) q).hom =
      (canonical T h q).hom := by
  rw [ResolutionSign.canonical_naturality T h (reindex h e) (𝟙 K) e.hom (by simp)]
  change _ ≫ homologyMap ((T.mapHomologicalComplex _).map (𝟙 K)) q = _
  rw [CategoryTheory.Functor.map_id,homologyMap_id,Category.comp_id]

theorem reindex_comparison (q : ℕ) (x : (T.rightDerived q).obj A) :
    comparison (reindex h e) sq i q ((T.rightDerived q).map e.hom x) =
      comparison h sq i q x := by
  simp only [comparison_apply,DerivedAcross.realize,Iso.trans_hom,AddCommGrpCat.comp_apply]
  have v := ConcreteCategory.congr_hom (reindex_hom h e q) x
  rw [AddCommGrpCat.comp_apply] at v
  rw [v]

end ANNS.ChapterII.LocalDeRham.Realized
