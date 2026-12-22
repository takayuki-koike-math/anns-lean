module

public import ANNS.ChapterIII.KazamaInverseSquare

/-! # ANNS III.2.198. Inverse image of Yoneda extensions over opens, and the connecting morphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.InverseImage

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext BaseMap.left BaseMap.right BaseMap.additive
variable {X Y : TopCat.{0}} {B D : Opens Y} {G H : Opens X}
variable {F : AbSheaf X} {T : AbSheaf Y} (f : Y ⟶ X)
variable (i : B ≤ BaseMap.pre f G) (j : D ≤ BaseMap.pre f H)

variable (a : F ⟶ (BaseMap.push f).obj T)

/-- The degree-n map is formed from the exact inverse image, the tautological
    map of free sheaves, and the adjoint of the coefficient map. -/
def pullExt (n : ℕ) : Along.ambient F G n →+ Along.ambient T B n where
  toFun x := ((Ext.mk₀ (arrow f i)).comp
    (Ext.mapExactFunctor.{0} (BaseMap.inv f) x) (zero_add n)).comp
      (Ext.mk₀ (BaseMap.adjoint f a)) (add_zero n)
  map_zero' := by rw [Ext.mapExactFunctor_zero,Ext.comp_zero,Ext.zero_comp]
  map_add' x y := by rw [Ext.mapExactFunctor_add,Ext.comp_add,Ext.add_comp]

theorem pullExt_mk (k : generator G ⟶ F) :
    pullExt f i a 0 (Ext.mk₀ k) =
      Ext.mk₀ ((arrow f i ≫ (BaseMap.inv f).map k) ≫ BaseMap.adjoint f a) := by
  change ((Ext.mk₀ (arrow f i)).comp
    (Ext.mapExactFunctor (BaseMap.inv f) (Ext.mk₀ k)) (zero_add 0)).comp
      (Ext.mk₀ (BaseMap.adjoint f a)) (add_zero 0) = _
  rw [Ext.mapExactFunctor_mk₀,Ext.mk₀_comp_mk₀,Ext.mk₀_comp_mk₀]

theorem pullExt_zero (x : Along.ambient F G 0) :
    zeroth T B (pullExt f i a 0 x) = onSec f i a (zeroth F G x) := by
  obtain ⟨k,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [pullExt_mk,zeroth_mk,zeroth_mk,arrow_adjoint]

theorem map_ext_square {S : ShortComplex (AbSheaf Y)} {R : ShortComplex (AbSheaf X)}
    (b : S.ShortExact) (e : R.ShortExact) (v : S ⟶ R.map (BaseMap.inv f))
    (x : Ext.{0} R.X₁ F 0) :
    ((Ext.mk₀ v.τ₃).comp
      (Ext.mapExactFunctor (BaseMap.inv f) (e.extClass.comp x (add_zero 1))) (zero_add 1)).comp
        (Ext.mk₀ (BaseMap.adjoint f a)) (add_zero 1) =
    b.extClass.comp (((Ext.mk₀ v.τ₁).comp
      (Ext.mapExactFunctor (BaseMap.inv f) x) (zero_add 0)).comp
        (Ext.mk₀ (BaseMap.adjoint f a)) (add_zero 0)) (add_zero 1) := by
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass]
  exact (congrArg (fun y => Ext.comp y (Ext.mk₀ (BaseMap.adjoint f a)) (add_zero 1))
    (Suspension.ext_square b (e.map_of_exact (BaseMap.inv f)) v
      (Ext.mapExactFunctor (BaseMap.inv f) x))).trans
        (Ext.comp_assoc_of_third_deg_zero _ _ _ _)

theorem pullExt_delta (x : Along.ambient F (G ⊓ H) 0) :
    pullExt f (sup_pre f i j) a 1
      ((Opens.mayerVietorisSquare G H).δ F 0 1 rfl x) =
    (Opens.mayerVietorisSquare B D).δ T 0 1 rfl
      (pullExt f (inf_pre f i j) a 0 x) :=
  map_ext_square f a (Opens.mayerVietorisSquare B D).shortComplex_shortExact
    (Opens.mayerVietorisSquare G H).shortComplex_shortExact (inverseSquare f i j) x

theorem pullExt_obstruction (s : S F.obj (G ⊓ H)) :
    pullExt f (sup_pre f i j) a 1 (obstruction F G H s) =
      obstruction T B D (onSec f (inf_pre f i j) a s) := by
  let x := (zeroth F (G ⊓ H)).symm s
  have e : pullExt f (inf_pre f i j) a 0 x =
      (zeroth T (B ⊓ D)).symm (onSec f (inf_pre f i j) a s) := by
    apply (zeroth T (B ⊓ D)).injective
    exact (pullExt_zero f (inf_pre f i j) a x).trans
      ((congrArg (onSec f (inf_pre f i j) a) ((zeroth F _).apply_symm_apply s)).trans
        ((zeroth T _).apply_symm_apply _).symm)
  exact (pullExt_delta f i j a x).trans
    (congrArg (fun y : Along.ambient T (B ⊓ D) 0 =>
      (Opens.mayerVietorisSquare B D).δ T 0 1 rfl y) e)

end ANNS.ChapterIII.Kazama.InverseImage
