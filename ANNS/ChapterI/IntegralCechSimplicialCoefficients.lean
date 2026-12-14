module

public import ANNS.ChapterI.IntegralCoefficientMaps
public import ANNS.ChapterI.IntegralCechSimplicialGlobalEdge
public import ANNS.ChapterI.IntegralFirstQuadrantMaps

/-! # Change of arbitrary abelian coefficients on the actual Cech-simplicial total complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped BigOperators Simplicial

namespace ANNS.Integral.CechSimplicial

universe u v w z
variable {X : SSet.{u}} {κ : Type v} (U : κ → X.Subcomplex)
    {F : Type w} {G : Type z} [AddCommGroup F] [AddCommGroup G] (f : F →ₗ[ℤ] G)

def coefficientMap (p q : ℕ) : Cochain U F p q →ₗ[ℤ] Cochain U G p q where
  toFun c t s := f (c t s)
  map_add' a b := by funext t s; exact f.map_add _ _
  map_smul' z a := by funext t s; exact f.map_smul z _

theorem coefficientMap_coboundary (p q : ℕ) (c : Cochain U F p q) :
    coefficientMap U f p (q+1) (coboundary U F p q c)=
      coboundary U G p q (coefficientMap U f p q c) := by
  funext t s
  change f (coboundary U F p q c t s)=_
  rw [coboundary_apply,coboundary_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul]
  rfl

theorem coefficientMap_differential (p q : ℕ) (c : Cochain U F p q) :
    coefficientMap U f (p+1) q (differential U F p q c)=
      differential U G p q (coefficientMap U f p q c) := by
  funext t
  exact SimplicialCochains.coefficientMap_d (intersection U t : SSet) f p (c t)

def coefficientHom : FirstQuadrant.Hom (signedDiagram U F) (signedDiagram U G) where
  component p q := coefficientMap U f q p
  horizontal p q := coefficientMap_coboundary U f q p
  vertical p q c := by
    change coefficientMap U f (q+1) p ((-1 : ℤ)^p • differential U F q p c)=
      (-1 : ℤ)^p • differential U G q p (coefficientMap U f q p c)
    rw [map_smul,coefficientMap_differential]

end ANNS.Integral.CechSimplicial
