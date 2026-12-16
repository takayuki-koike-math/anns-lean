module

public import ANNS.ChapterII.UnderlyingComparison
public import ANNS.ChapterII.CechGlobalCoefficients
public import ANNS.ChapterII.CechGlobalComparison

/-! # ANNS II.3.66. Unique comparison of derived functors and global Čech cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Underlying

universe u

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext enough
variable {X : TopCat.{u}} {F G : AbSheaf X} {n : ℕ}

open SheafModules
attribute [local instance] ANNS.ChapterII.sections_additive
variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {S T : ShortComplex (SheafOfModules.{u} R)}


theorem compare_unique
    (f : ∀ (M : SheafOfModules.{u} R) (q : ℕ), (D R q).obj M → H M q)
    (hz : ∀ M x, f M 0 x = (base R).equiv M x)
    (hd : ∀ (S : ShortComplex (SheafOfModules.{u} R)) (h : S.ShortExact)
      (q : ℕ) (x : (D R q).obj S.X₃), f S.X₁ (q+1) (δ h q x) = δ' h q (f S.X₃ q x))
    (M : SheafOfModules.{u} R) (q : ℕ) (x : (D R q).obj M) :
    f M q x = compare M q x := by
  induction q generalizing M with
  | zero => exact hz M x
  | succ q ih =>
    obtain ⟨t,rfl⟩ := onto (short M) q x
    exact (hd _ (short M) q t).trans ((congrArg (δ' (short M) q) (ih _ t)).trans
      (compare_δ (short M) q t).symm)

def via (M : SheafOfModules.{u} R) (e : (forgetAb R).obj M ≅ F) (q : ℕ) :
    (D R q).obj M ≃+ Hs F q :=
  let i := (Sheaf.functorH.{u} (Opens.grothendieckTopology X) q).mapIso e
  (compare M q).trans
    (AddEquiv.ofBijective i.hom.hom ((ConcreteCategory.isIso_iff_bijective i.hom).mp inferInstance))

theorem via_apply (M : SheafOfModules.{u} R) (e : (forgetAb R).obj M ≅ F) (q : ℕ)
    (x : (D R q).obj M) : via M e q x = Sheaf.H.map e.hom q (compare M q x) := rfl

def functorIso (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (q : ℕ) :
    D R q ⋙ forget₂ _ AddCommGrpCat.{u} ≅
      forgetAb R ⋙ Sheaf.functorH.{u} (Opens.grothendieckTopology X) q :=
  NatIso.ofComponents (fun M ↦
    { hom := AddCommGrpCat.ofHom (compare M q).toAddMonoidHom
      inv := AddCommGrpCat.ofHom (compare M q).symm.toAddMonoidHom
      hom_inv_id := ConcreteCategory.hom_ext _ _ (compare M q).symm_apply_apply
      inv_hom_id := ConcreteCategory.hom_ext _ _ (compare M q).apply_symm_apply })
    (fun f ↦ ConcreteCategory.hom_ext _ _ (compare_natural f q))

theorem acyclic (M : SheafOfModules.{u} R)
    (h : definition_3_48 (SheafOfModules.evaluation R (op ⊤)) M) (n : ℕ) :
    Subsingleton (H M (n+1)) := by
  have hz : IsZero ((D R (n+1)).obj M) := h _ (Nat.succ_pos n)
  have : Subsingleton ((D R (n+1)).obj M) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  exact (compare M (n+1)).surjective.subsingleton

variable [T2Space X] [ParacompactSpace X]

def fromGlobal (F : AbSheaf X) (q : ℕ) : Global F q ≃+ Hs F q :=
  AddEquiv.ofBijective (globalMap F q).hom (global_bijective _ q)

def cech (M : SheafOfModules.{u} R) (q : ℕ) :
    Global ((forgetAb R).obj M) q ≃+ (D R q).obj M :=
  (fromGlobal _ q).trans (compare M q).symm

theorem cech_apply (M : SheafOfModules.{u} R) (q : ℕ) (z : Global ((forgetAb R).obj M) q) :
    compare M q (cech M q z) = globalMap ((forgetAb R).obj M) q z :=
  (compare M q).apply_symm_apply _

theorem cech_natural (f : L ⟶ M) (q : ℕ) (z : Global ((forgetAb R).obj L) q) :
    cech M q (globalCoeff ((forgetAb R).map f) q z) = (D R q).map f (cech L q z) := by
  apply (compare M q).injective
  rw [cech_apply,global_natural,compare_natural,cech_apply]

end ANNS.ChapterII.Underlying
