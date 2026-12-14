module

public import ANNS.ChapterI.CechCochains
public import ANNS.ChapterI.OpenFormRestrictions

/-! # The actual Cech-de Rham double complex of an open Euclidean cover

Components are smooth forms on finite intersections, with the genuine
restriction and exterior derivative. Repeated indices are allowed. Empty
intersections contribute zero spaces, so retaining them does not add data.
The two unsigned differentials square to zero and commute, as in I.8.54.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace CategoryTheory
open scoped ContDiff Simplicial BigOperators

namespace ANNS.CechDeRham
open OpenEuclideanForms OpenFormRestriction

universe u v w
variable {E : Type u} {ι : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def intersection {n : ℕ} (t : Fin (n+1) → ι) : Opens E :=
  ⟨{x | ∀ i,x ∈ U (t i)},by
    have h : IsOpen (⋂ i : Fin (n+1),(U (t i) : Set E)) :=
      isOpen_iInter_of_finite (fun i ↦ (U (t i)).isOpen)
    convert h using 1
    ext x
    simp⟩

omit [NormedSpace ℝ E] in
theorem intersection_mem {n : ℕ} (t : Fin (n+1) → ι) (x : E) :
    x ∈ intersection U t ↔ ∀ i,x ∈ U (t i) := Iff.rfl

omit [NormedSpace ℝ E] in
theorem intersection_le {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : Fin (n+1) → ι) :
    intersection U t ≤ intersection U (t ∘ f) := fun _ hx i ↦ hx (f i)

abbrev Cochain (p q : ℕ) := ∀ t : Fin (q+1) → ι,Space (F := F) (intersection U t) p

theorem empty_component (p q : ℕ) (c : Cochain (F := F) U p q) (t : Fin (q+1) → ι)
    (h : ¬ (intersection U t : Set E).Nonempty) : c t=0 := by
  apply ext_of_eqOn (intersection U t)
  intro x hx
  exact (h ⟨x,hx⟩).elim

def cosimplicial (p : ℕ) : CosimplicialObject (ModuleCat.{max u v w} ℂ) where
  obj n := ModuleCat.of ℂ (Cochain (F := F) U p n.len)
  map f := ModuleCat.ofHom
    { toFun c := fun t ↦ restriction (intersection U t) (intersection U (t ∘ f.toOrderHom))
        (intersection_le U f.toOrderHom t) (c (t ∘ f.toOrderHom))
      map_add' a b := by funext t; exact map_add _ _ _
      map_smul' z a := by
        funext t
        change restriction _ _ _ (z • a (t ∘ f.toOrderHom))=
          z • restriction _ _ _ (a (t ∘ f.toOrderHom))
        exact map_smul _ _ _ }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact restriction_self (intersection U t) (c t)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (restriction_comp (intersection U t) (intersection U (t ∘ g.toOrderHom))
      (intersection U (t ∘ (f ≫ g).toOrderHom)) (intersection_le U g.toOrderHom t)
      (intersection_le U f.toOrderHom (t ∘ g.toOrderHom))
      (c (t ∘ (f ≫ g).toOrderHom))).symm

def horizontalComplex (p : ℕ) : CochainComplex (ModuleCat.{max u v w} ℂ) ℕ :=
  _root_.AlgebraicTopology.AlternatingCofaceMapComplex.obj (cosimplicial (F := F) U p)

def coboundary (p q : ℕ) : Cochain (F := F) U p q →ₗ[ℂ] Cochain (F := F) U p (q+1) :=
  (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial (F := F) U p) q).hom

theorem coboundary_apply (p q : ℕ) (c : Cochain (F := F) U p q) (t : Fin (q+2) → ι) :
    coboundary U p q c t=∑ i : Fin (q+2),(-1 : ℤ)^(i : ℕ) •
      restriction (intersection U t) (intersection U (t ∘ i.succAbove))
        (intersection_le U i.succAbove t) (c (t ∘ i.succAbove)) := by
  simp [coboundary,_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CosimplicialObject.δ,cosimplicial]
  rfl

theorem coboundary_square (p q : ℕ) :
    (coboundary (F := F) U p (q+1)).comp (coboundary U p q)=0 :=
  ModuleCat.hom_ext_iff.mp
    (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial (F := F) U p) q)

def differential (p q : ℕ) : Cochain (F := F) U p q →ₗ[ℂ] Cochain (F := F) U (p+1) q where
  toFun c t := d (intersection U t) (c t)
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by
    funext t
    change d (intersection U t) (z • a t)=z • d (intersection U t) (a t)
    exact map_smul _ _ _

theorem differential_apply (p q : ℕ) (c : Cochain (F := F) U p q) (t : Fin (q+1) → ι) :
    differential U p q c t=d (intersection U t) (c t) := rfl

theorem differential_square (p q : ℕ) :
    (differential (F := F) U (p+1) q).comp (differential U p q)=0 := by
  apply LinearMap.ext
  intro c
  funext t
  exact d_square (intersection U t) (c t)

theorem differential_coboundary (p q : ℕ) (c : Cochain (F := F) U p q) :
    differential U p (q+1) (coboundary U p q c)=
      coboundary U (p+1) q (differential U p q c) := by
  funext t
  rw [differential_apply,coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,restriction_d]
  rfl

end ANNS.CechDeRham
