module

public import ANNS.ChapterII.CechBaseSections

/-! # ANNS II.3.79–81. Pull the Yoneda extension back by the exact inverse image and evaluate at the canonical unit section. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}


theorem left (f : Y ⟶ X) : PreservesFiniteLimits (inv f) := (Along.exact_inverse f).1
theorem right (f : Y ⟶ X) : PreservesFiniteColimits (inv f) := (Along.exact_inverse f).2
attribute [local instance] left right

theorem additive (f : Y ⟶ X) : (inv f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (inv f)
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] additive

abbrev integers (X : TopCat.{u}) : AbSheaf X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

abbrev atTop (F : AbSheaf X) : Hs F 0 ≃+ S F.obj ⊤ :=
  Sheaf.H.equiv₀.{u} F (isTerminalTop (α := Opens X))

variable (f : Y ⟶ X)

def one (X : TopCat.{u}) : Hs (integers X) 0 := Ext.mk₀ (𝟙 (integers X))

def origin : Hs ((inv f).obj (integers X)) 0 :=
  (atTop _).symm (sec f (unit f (integers X)) ⊤ (atTop (integers X) (one X)))

def extPull (F : AbSheaf X) (n : ℕ) : Hs F n →+ Hs ((inv f).obj F) n where
  toFun x := (origin f).comp (Ext.mapExactFunctor.{u} (inv f) x) (zero_add _)
  map_zero' := by rw [Ext.mapExactFunctor_zero,Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add,Ext.comp_add]

theorem extPull_map (b : F ⟶ F') (x : Hs F n) :
    extPull f F' n (Sheaf.H.map b n x) =
      Sheaf.H.map ((inv f).map b) n (extPull f F n x) := by
  change (origin f).comp (Ext.mapExactFunctor (inv f) (x.comp (Ext.mk₀ b) (add_zero n)))
    (zero_add _) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,← Ext.comp_assoc_of_third_deg_zero]
  rfl

theorem extPull_delta {T : ShortComplex (AbSheaf X)} (h : T.ShortExact) (x : Hs T.X₃ n) :
    extPull f T.X₁ (n+1) (connectingS h n x) =
      connectingS (h.map_of_exact (inv f)) n (extPull f T.X₃ n x) := by
  change (origin f).comp (Ext.mapExactFunctor (inv f) (x.comp h.extClass rfl)) (zero_add _) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega : 0+n+1=n+1)]
  rfl

theorem extPull_mk (k : integers X ⟶ F) :
    extPull f F 0 (Ext.mk₀ k) =
      (atTop _).symm (sec f (unit f F) ⊤ (atTop F (Ext.mk₀ k))) := by
  change (origin f).comp (Ext.mapExactFunctor (inv f) (Ext.mk₀ k)) (zero_add _) = _
  rw [Ext.mapExactFunctor_mk₀]
  change Sheaf.H.map ((inv f).map k) 0 (origin f) = _
  have he : Sheaf.H.map k 0 (one X) = Ext.mk₀ k := by
    change (Ext.mk₀ (𝟙 _)).comp (Ext.mk₀ k) (add_zero _) = _
    rw [Ext.mk₀_comp_mk₀,Category.id_comp]
  let s := atTop (integers X) (one X)
  have ht : k.hom.app (op ⊤) s = atTop F (Ext.mk₀ k) :=
    (Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens X)) k (one X)).trans
      (congrArg (atTop F) he)
  exact (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens Y)) ((inv f).map k)
    (sec f (unit f (integers X)) ⊤ s)).trans (congrArg (atTop ((inv f).obj F)).symm
      ((sec_square f (unit f (integers X)) (unit f F) k ((inv f).map k)
       ((adj f).unit.naturality k) ⊤ s).symm.trans (congrArg (sec f (unit f F) ⊤) ht)))

theorem extPull_sec (s : S F.obj ⊤) :
    extPull f F 0 ((atTop F).symm s) =
      (atTop _).symm (sec f (unit f F) ⊤ s) := by
  obtain ⟨k,h⟩ := (Ext.mk₀_bijective (integers X) F).2 ((atTop F).symm s)
  rw [← h,extPull_mk,h,AddEquiv.apply_symm_apply]

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
