module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.Algebra.Homology.Opposite
public import ANNS.ChapterII.AdditiveLocalFunctions
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # ANNS II.3.75. The alternating complex with sections on ordered intersections -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable (P : X.Presheaf AddCommGrpCat.{u}) (U : ι → Opens X)

def meet {n : ℕ} (t : Fin (n+1) → ι) : Opens X :=
  ⟨{x | ∀ i,x ∈ U (t i)},by
    have h : IsOpen (⋂ i, (U (t i) : Set X)) := isOpen_iInter_of_finite (fun i ↦ (U (t i)).isOpen)
    convert h using 1
    ext x
    simp⟩

theorem meet_le {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : Fin (n+1) → ι) :
    meet U t ≤ meet U (t ∘ f) := fun _ hx i ↦ hx (f i)

abbrev S (W : Opens X) := P.obj (op W)
abbrev C (n : ℕ) := ∀ t : Fin (n+1) → ι, S P (meet U t)

def res {V W : Opens X} (i : V ≤ W) : S P W →+ S P V :=
  (P.map (homOfLE i).op).hom

@[simp] theorem res_id {W : Opens X} (x : S P W) : res P (le_refl W) x = x :=
  ConcreteCategory.congr_hom (P.map_id _) x

@[simp] theorem res_res {V W Z : Opens X} (i : V ≤ W) (j : W ≤ Z) (x : S P Z) :
    res P i (res P j x) = res P (i.trans j) x :=
  (ConcreteCategory.congr_hom (P.map_comp (homOfLE j).op (homOfLE i).op) x).symm

def cosimplicial : CosimplicialObject (ModuleCat.{u} ℤ) where
  obj n := ModuleCat.of ℤ (C P U n.len)
  map f := ModuleCat.ofHom {
    toFun := fun c t ↦ res P (meet_le U f.toOrderHom t) (c (t ∘ f.toOrderHom))
    map_add' := by intro c d; funext t; exact map_add _ _ _
    map_smul' := by intro z c; funext t; exact map_zsmul _ _ _ }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact res_id P (c t)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (meet_le U g.toOrderHom t) (meet_le U f.toOrderHom (t ∘ g.toOrderHom))
      (c (t ∘ (f ≫ g).toOrderHom))).symm

abbrev oppositeObject := (cosimplicialSimplicialEquiv _).functor.obj (op (cosimplicial P U))
abbrev complex : CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((alternatingFaceMapComplex _).obj (oppositeObject P U)).unop

def coboundary (q : ℕ) : C P U q →ₗ[ℤ] C P U (q+1) :=
  (AlternatingCofaceMapComplex.objD (cosimplicial P U) q).hom

theorem coboundary_eq (q : ℕ) :
    coboundary P U q = ((complex P U).d q (q+1)).hom := by
  rw [coboundary,AlternatingCofaceMapComplex.d_eq_unop_d]
  change _ = (((alternatingFaceMapComplex _).obj (oppositeObject P U)).d (q+1) q).unop.hom
  rw [alternatingFaceMapComplex_obj_d]

theorem coboundary_apply (q : ℕ) (c : C P U q) (t : Fin (q+2) → ι) :
    coboundary P U q c t = ∑ i : Fin (q+2), (-1:ℤ)^i.val •
      res P (meet_le U i.succAbove t) (c (t ∘ i.succAbove)) := by
  simp [coboundary,AlternatingCofaceMapComplex.objD,CosimplicialObject.δ,cosimplicial]
  rfl

theorem coboundary_sq (q : ℕ) (c : C P U q) :
    coboundary P U (q+1) (coboundary P U q c) = 0 := by
  rw [coboundary_eq,coboundary_eq]
  exact ConcreteCategory.congr_hom ((complex P U).d_comp_d _ _ _) c

abbrev H (q : ℕ) := (complex P U).homology q

end OrderedCech

end ANNS.ChapterII
