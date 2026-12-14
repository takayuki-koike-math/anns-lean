module

public import ANNS.ChapterI.IntegralSimplicialFunctionCochains
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-! # The actual Cech–simplicial double complex

Coefficients are functions on simplices in finite intersections of
simplicial subcomplexes. Both unsigned differentials are the literal
alternating differentials, and commute. For a topological cover the
subcomplexes will be the singular simplices lying in its members.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.Integral.CechSimplicial

universe u v w
variable {X : SSet.{u}} {κ : Type v} (U : κ → X.Subcomplex)
    (F : Type w) [AddCommGroup F]

def intersection {n : ℕ} (t : Fin (n+1) → κ) : X.Subcomplex := ⨅ i,U (t i)

theorem intersection_le {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : Fin (n+1) → κ) :
    intersection U t ≤ intersection U (t ∘ f) :=
  le_iInf (fun i ↦ iInf_le (fun j ↦ U (t j)) (f i))

def inclusion {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : Fin (n+1) → κ) :
    (intersection U t : SSet) ⟶ (intersection U (t ∘ f) : SSet) :=
  SSet.Subcomplex.homOfLE (intersection_le U f t)

abbrev Cochain (p q : ℕ) := ∀ t : Fin (q+1) → κ,
  SimplicialCochains.Cochain (intersection U t : SSet) F p

def cosimplicial (p : ℕ) : CosimplicialObject (ModuleCat.{max u v w} ℤ) where
  obj n := ModuleCat.of ℤ (Cochain U F p n.len)
  map f := ModuleCat.ofHom
    { toFun c t := SimplicialCochains.pullback F (inclusion U f.toOrderHom t) p
        (c (t ∘ f.toOrderHom))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := by apply ModuleCat.hom_ext; rfl
  map_comp _ _ := by apply ModuleCat.hom_ext; rfl

def coboundary (p q : ℕ) : Cochain U F p q →ₗ[ℤ] Cochain U F p (q+1) :=
  (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial U F p) q).hom

theorem coboundary_apply (p q : ℕ) (c : Cochain U F p q) (t : Fin (q+2) → κ) :
    coboundary U F p q c t=∑ i : Fin (q+2),(-1 : ℤ)^i.val •
      SimplicialCochains.pullback F (inclusion U i.succAbove t) p (c (t ∘ i.succAbove)) := by
  simp [coboundary,_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CosimplicialObject.δ,cosimplicial]
  rfl

theorem coboundary_square (p q : ℕ) (c : Cochain U F p q) :
    coboundary U F p (q+1) (coboundary U F p q c)=0 :=
  LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial U F p) q)) c

def differential (p q : ℕ) : Cochain U F p q →ₗ[ℤ] Cochain U F (p+1) q where
  toFun c t := SimplicialCochains.differential (intersection U t : SSet) F p (c t)
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by
    funext t
    exact map_smul (SimplicialCochains.differential (intersection U t : SSet) F p) z (a t)

theorem differential_apply (p q : ℕ) (c : Cochain U F p q) (t : Fin (q+1) → κ) :
    differential U F p q c t=SimplicialCochains.differential (intersection U t : SSet) F p (c t) := rfl

theorem differential_square (p q : ℕ) (c : Cochain U F p q) :
    differential U F (p+1) q (differential U F p q c)=0 := by
  funext t
  exact SimplicialCochains.differential_square (intersection U t : SSet) F p (c t)

theorem differential_coboundary (p q : ℕ) (c : Cochain U F p q) :
    differential U F p (q+1) (coboundary U F p q c)=
      coboundary U F (p+1) q (differential U F p q c) := by
  funext t
  rw [differential_apply,coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,← SimplicialCochains.pullback_differential]
  rfl

end ANNS.Integral.CechSimplicial
