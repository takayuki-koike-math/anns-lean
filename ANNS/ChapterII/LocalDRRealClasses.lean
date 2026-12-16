module

public import ANNS.ChapterII.LocalDRRealMap
public import ANNS.ChapterII.ResolutionRowRepresentative
public import ANNS.ChapterI.NonnegativeCohomologyRepresentatives

/-! # ANNS II.3.65, II.3.73. Closed elements in the abelian realization of a complex of complex vector spaces. -/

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


theorem ab_closed (q : ℕ) (z : cycles δ q) :
    (applied forgetℂ (complex δ sq)).d q (q+1) z.val = 0 := by
  change (complex δ sq).d q (q+1) z.val = 0
  simp only [complex,CochainComplex.of_d]
  exact z.property

theorem ab_class (q : ℕ) (z : cycles δ q) :
    (classIso forgetℂ (complex δ sq) q).hom
      (cocycleClass (applied forgetℂ (complex δ sq)) q z.val (ab_closed sq q z)) =
      homologyClass δ sq q z := by
  let Z := complex δ sq
  let L := applied forgetℂ Z
  let y := L.cyclesMk (i := q) z.val (q+1) (by simp) (ab_closed sq q z)
  have hy : (cycleIso forgetℂ Z q).hom y =
      Z.cyclesMk (i := q) z.val (q+1) (by simp) (ab_closed sq q z) := by
    apply (AddCommGrpCat.mono_iff_injective (forgetℂ.map (Z.iCycles q))).mp inferInstance
    rw [← ConcreteCategory.comp_apply,DerivedSquare.cycles_i]
    exact (L.i_cyclesMk _ _ _ _).trans (Z.i_cyclesMk _ _ _ _).symm
  change (classIso forgetℂ Z q).hom (L.homologyπ q y) = _
  rw [← ConcreteCategory.comp_apply,DerivedSquare.cycles_π,ConcreteCategory.comp_apply,hy]
  rfl

omit [PreservesFiniteLimits T] in
theorem mapped_closed (q : ℕ) (z : cycles δ q) :
    (applied T K).d q (q+1) (i.hom.f q z.val) = 0 := by
  rw [← AddCommGrpCat.comp_apply,i.hom.comm,AddCommGrpCat.comp_apply,ab_closed sq q z,map_zero]

theorem comparison_iff (q : ℕ) (x : (T.rightDerived q).obj A) (z : cycles δ q) :
    comparison h sq i q x = classOf δ sq q z ↔
    (canonical T h q).hom x =
      cocycleClass (applied T K) q (i.hom.f q z.val) (mapped_closed sq i q z) := by
  rw [comparison_apply,← homologyEquiv_homologyClass,(homologyEquiv δ sq q).injective.eq_iff,
    ← ab_class,← ResolutionRow.rep_map q i.hom z.val (ab_closed sq q z)]
  let e := homologyMapIso i.symm q ≪≫ classIso forgetℂ (complex δ sq) q
  let w := cocycleClass (applied forgetℂ (complex δ sq)) q z.val (ab_closed sq q z)
  have he : homologyMap i.hom q ≫ e.hom = (classIso forgetℂ (complex δ sq) q).hom := by
    change (homologyMapIso i.symm q).inv ≫ (homologyMapIso i.symm q).hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  have hi := (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
  change e.hom ((canonical T h q).hom x) = (classIso forgetℂ (complex δ sq) q).hom w ↔ _
  exact (iff_of_eq (congrArg (fun u ↦ e.hom ((canonical T h q).hom x) = u)
    (ConcreteCategory.congr_hom he w).symm)).trans hi.eq_iff

end ANNS.ChapterII.LocalDeRham.Realized
