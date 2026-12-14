module

public import ANNS.ChapterI.CechDeRhamComplex
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # The actual Cech-de Rham bicomplex and its total complex

The outer index is the covering degree q, and the inner index is the form
degree p. Thus mathlib's totalization uses exactly delta + (-1)^q d, the
sign convention in ANNS I.8.54 and Appendix A.1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace CategoryTheory
open scoped ContDiff

namespace ANNS.CechDeRham

instance natUpTensorSigns : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun i ↦ (-1 : ℤˣ)^i.toAdd) (by simp [pow_add])
  rel_add p q r hpq := by change p+1=q at hpq; change p+r+1=q+r; omega
  add_rel p q r hpq := by change p+1=q at hpq; change r+p+1=r+q; omega
  ε'_succ := by
    intro p q hpq
    change p+1=q at hpq
    subst q
    simp [pow_succ,mul_comm]

universe u v w
variable {E : Type u} {ι : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def verticalComplex (q : ℕ) : CochainComplex (ModuleCat.{max u v w} ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (Cochain (F := F) U p q))
    (fun p ↦ ModuleCat.ofHom (differential U p q)) (fun p ↦
      ModuleCat.hom_ext (differential_square U p q))

def horizontalMap (q : ℕ) : verticalComplex (F := F) U q ⟶ verticalComplex (F := F) U (q+1) :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (coboundary U p q)) (fun p ↦ by
    simp only [verticalComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact differential_coboundary U p q)

theorem horizontalMap_square (q : ℕ) :
    horizontalMap (F := F) U q ≫ horizontalMap U (q+1)=0 := by
  ext p x
  exact LinearMap.congr_fun (coboundary_square U p q) x

def bicomplex : HomologicalComplex₂ (ModuleCat.{max u v w} ℂ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (verticalComplex (F := F) U) (horizontalMap U) (horizontalMap_square U)

def totalComplex : CochainComplex (ModuleCat.{max u v w} ℂ) ℕ :=
  (bicomplex (F := F) U).total (ComplexShape.up ℕ)

theorem total_square (n : ℕ) :
    (totalComplex (F := F) U).d n (n+1) ≫ (totalComplex U).d (n+1) (n+2)=0 :=
  (totalComplex (F := F) U).d_comp_d n (n+1) (n+2)

theorem bicomplex_horizontal (p q : ℕ) :
    ((bicomplex (F := F) U).d q (q+1)).f p=ModuleCat.ofHom (coboundary U p q) := by
  simp [bicomplex,horizontalMap,CochainComplex.of_d]

theorem bicomplex_vertical (p q : ℕ) :
    ((bicomplex (F := F) U).X q).d p (p+1)=ModuleCat.ofHom (differential U p q) := by
  simp [bicomplex,verticalComplex,CochainComplex.of_d]

theorem total_d_on_summand (p q : ℕ) :
    (bicomplex (F := F) U).ιTotal (ComplexShape.up ℕ) q p (q+p) rfl ≫
      (totalComplex U).d (q+p) (q+p+1)=
    ModuleCat.ofHom (coboundary U p q) ≫
      (bicomplex U).ιTotal (ComplexShape.up ℕ) (q+1) p (q+p+1) (by change q+1+p=q+p+1; omega)+
    ((-1 : ℤˣ)^q) • (ModuleCat.ofHom (differential U p q) ≫
      (bicomplex U).ιTotal (ComplexShape.up ℕ) q (p+1) (q+p+1) (by change q+(p+1)=q+p+1; omega)) := by
  let K := bicomplex (F := F) U
  change K.ιTotal (ComplexShape.up ℕ) q p (q+p) rfl ≫
    (K.D₁ (ComplexShape.up ℕ) (q+p) (q+p+1)+K.D₂ (ComplexShape.up ℕ) (q+p) (q+p+1))=_
  rw [Preadditive.comp_add,K.ι_D₁,K.ι_D₂,
    K.d₁_eq (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel q (q+1) from rfl) p (q+p+1) (by change q+1+p=q+p+1; omega),
    K.d₂_eq (ComplexShape.up ℕ) q (show (ComplexShape.up ℕ).Rel p (p+1) from rfl) (q+p+1) (by change q+(p+1)=q+p+1; omega)]
  change (1 : ℤˣ) • _+((-1 : ℤˣ)^q) • _=_
  rw [one_smul]
  simp only [K,bicomplex_horizontal,bicomplex_vertical]

end ANNS.CechDeRham
