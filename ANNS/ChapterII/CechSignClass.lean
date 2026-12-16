module

public import ANNS.ChapterII.UnderlyingGlobal
public import ANNS.ChapterII.CechDerivedBoundary
public import ANNS.ChapterII.ResolutionSignInjective

/-! # ANNS II.3.49, II.3.79 and A.1.5. Cocycles and the connecting map for module sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechSign

universe u
open OrderedCech OrderedCech.Comparison
open Underlying
attribute [local instance] OrderedCech.has_ext enough ANNS.ChapterII.sections_additive
variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {M N : SheafOfModules.{u} R} {n : ℕ} (hu : iSup U = ⊤)

abbrev Γ (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :=
  SheafOfModules.evaluation.{u} R (op ⊤)

instance gamma_additive : (Γ R).Additive :=
  inferInstanceAs (SheafOfModules.evaluation.{u} R (op ⊤)).Additive

abbrev ab (M : SheafOfModules.{u} R) := (forgetAb R).obj M

abbrev C (M : SheafOfModules.{u} R) (U : ι → Opens X) (n : ℕ) := A (ab M) U n

abbrev push (U : ι → Opens X) (f : M ⟶ N) (n : ℕ) :=
  cm U ((forgetAb R).map f) n

abbrev aug (M : SheafOfModules.{u} R) (U : ι → Opens X) (s : (Γ R).obj M) :=
  augmentation (ab M) U s

theorem push_comp (f : M ⟶ N) {P : SheafOfModules.{u} R} (g : N ⟶ P) (c : C M U n) :
    push U g n (push U f n c) = push U (f ≫ g) n c := by
  unfold push
  rw [cm_comp,CategoryTheory.Functor.map_comp]

theorem push_mono (U : ι → Opens X) (f : M ⟶ N) [Mono f] (n : ℕ) :
    Function.Injective (push U f n) := cm_mono _ _ _

theorem push_aug (f : M ⟶ N) (s : (Γ R).obj M) :
    push U f 0 (aug M U s) = aug N U ((Γ R).map f s) :=
  aug_cm U _ _

def via (hu : iSup U = ⊤) (M : SheafOfModules.{u} R) (n : ℕ) :
    Hc (ab M) U n →+ (D R n).obj M :=
  (compare M n).symm.toAddMonoidHom.comp (kappa (ab M) n hu)

theorem via_natural (f : M ⟶ N) (z : Hc (ab M) U n) :
    via hu N n (hm U ((forgetAb R).map f) n z) = (D R n).map f (via hu M n z) := by
  apply (compare N n).injective
  rw [compare_natural]
  exact ((compare N n).apply_symm_apply _).trans
    ((kappa_natural _ hu z).trans (congrArg (Sheaf.H.map _ _)
      ((compare M n).apply_symm_apply _).symm))

theorem via_shift {T : ShortComplex (SheafOfModules.{u} R)} (ht : T.ShortExact)
    (a : C T.X₁ U (n+1)) (ha : d (ab T.X₁) U (n+1) a = 0)
    (b : C T.X₂ U n) (hb : d (ab T.X₂) U n b = push U T.f (n+1) a) :
    via hu T.X₁ (n+1) (cl a ha) = δ ht n (via hu T.X₃ n
      (cl (push U T.g n b) (shift_closed (T := T.map (forgetAb R)) b a hb))) := by
  apply (compare T.X₁ (n+1)).injective
  rw [compare_δ]
  exact ((compare T.X₁ _).apply_symm_apply _).trans
    ((kappa_primitive (forgetExact ht) hu a ha b hb).trans
      (congrArg (δ' ht n) ((compare T.X₃ _).apply_symm_apply _).symm))

theorem via_zero (s : (Γ R).obj M) :
    via hu M 0 (cl (aug M U s) (augmentation_closed _ _ _)) =
      (Γ R).toRightDerivedZero.app M s := by
  apply (compare M 0).injective
  refine ((compare M 0).apply_symm_apply _).trans ?_
  rw [← aug_rep hu, kappa_zero]
  have w := ConcreteCategory.congr_hom (Iso.hom_inv_id_assoc (sectionsIso (ab M) hu)
    (sheafZero (ab M)).inv) s
  rw [ConcreteCategory.comp_apply] at w
  refine w.trans ?_
  change _ = (sheafZero (ab M)).inv
    (((Γ R).rightDerivedZeroIsoSelf.hom.app M) ((Γ R).toRightDerivedZero.app M s))
  rw [← ConcreteCategory.comp_apply,CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app]
  rfl

end ANNS.ChapterII.CechSign
