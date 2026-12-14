module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Topology.Basic

/-! # The literal unrestricted Čech complex in ANNS I.7.24

Indices may repeat and are not ordered. Cochains are functions on tuples
whose intersection is nonempty, exactly as in the displayed definition.
The cosimplicial structure gives the alternating coboundary and its square
zero using mathlib's proved alternating-coface construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.CechCochains

universe u v w
variable {X : Type u} {ι : Type w} (U : ι → Set X)

def Tuple (n : ℕ) := {t : Fin (n+1) → ι // ∃ x,∀ i,x ∈ U (t i)}

def restrict {m n : SimplexCategory} (f : m ⟶ n) (t : Tuple U n.len) : Tuple U m.len :=
  ⟨fun i ↦ t.1 (f.toOrderHom i),by
    obtain ⟨x,hx⟩ := t.2
    exact ⟨x,fun i ↦ hx (f.toOrderHom i)⟩⟩

@[simp] theorem restrict_id (n : SimplexCategory) (t : Tuple U n.len) :
    restrict U (𝟙 n) t = t := rfl

@[simp] theorem restrict_comp {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n)
    (t : Tuple U n.len) : restrict U (f ≫ g) t = restrict U f (restrict U g t) := rfl

variable (G : Type v) [AddCommGroup G]

abbrev Cochain (n : ℕ) := Tuple U n → G

def cosimplicial : CosimplicialObject (ModuleCat.{max v w} ℤ) where
  obj n := ModuleCat.of ℤ (Cochain U G n.len)
  map f := ModuleCat.ofHom
    { toFun c := fun t ↦ c (restrict U f t)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := by apply ModuleCat.hom_ext; rfl
  map_comp _ _ := by apply ModuleCat.hom_ext; rfl

def complex : CochainComplex (ModuleCat.{max v w} ℤ) ℕ :=
  _root_.AlgebraicTopology.AlternatingCofaceMapComplex.obj (cosimplicial U G)

def coboundary (q : ℕ) : Cochain U G q →ₗ[ℤ] Cochain U G (q+1) :=
  (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial U G) q).hom

/-- Omission of the i-th vertex preserves nonemptiness of the intersection. -/
def omitIndex {q : ℕ} (i : Fin (q+2)) (t : Tuple U (q+1)) : Tuple U q :=
  restrict U (SimplexCategory.δ i) t

@[simp] theorem omit_val {q : ℕ} (i : Fin (q+2)) (t : Tuple U (q+1)) (j : Fin (q+1)) :
    (omitIndex U i t).1 j = t.1 (i.succAbove j) := rfl

/-- The displayed alternating omission formula of Proposition I.7.24. -/
theorem coboundary_apply (q : ℕ) (c : Cochain U G q) (t : Tuple U (q+1)) :
    coboundary U G q c t = ∑ i : Fin (q+2),(-1 : ℤ)^(i : ℕ) • c (omitIndex U i t) := by
  simp [coboundary,_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CosimplicialObject.δ,cosimplicial,omitIndex]

theorem coboundary_sq (q : ℕ) :
    (coboundary U G (q+1)).comp (coboundary U G q) = 0 :=
  ModuleCat.hom_ext_iff.mp
    (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial U G) q)

theorem coboundary_coboundary (q : ℕ) (c : Cochain U G q) :
    coboundary U G (q+1) (coboundary U G q c) = 0 :=
  LinearMap.congr_fun (coboundary_sq U G q) c

end ANNS.CechCochains
