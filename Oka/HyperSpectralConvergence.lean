module

public import Oka.HyperConvergence

/-! Strong convergence in each degree for the spectral sequence of a right derived functor on a bounded-below complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper.Filtration
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 134000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (M : DerivedCategory.Plus C)

def convergence (a : ℤ) [M.IsGE a] (n : ℤ) :
    Convergence (sequence F M) a n ((derivedH F n).obj M) where
  obj q := stage (spectral F M) n q
  emb q := inc (spectral F M) n q ≫ (abutment F M n).hom
  mono _ := by infer_instance
  next q := rise (spectral F M) n (sliceArrow q)
  fac q := by rw [← assoc,rise_inc]
  zero q e := starts F M a q n e
  full q e := by let _ := exhausts F M q n e; infer_instance
  gr q := grade (spectral F M) n (sliceArrow q)
  out q := proj (spectral F M) n (sliceArrow q)
  comp q := rise_proj _ _ _
  exact q := Filtration.exact _ _ _
  stable r q hr l h := by
    have e := stablePage F M a r (n-q) q hr l h
    rw [sub_add_cancel] at e
    exact e

def stabilization (a : ℤ) [M.IsGE a] (n q : ℤ) (l : a ≤ q) (u : q ≤ n)
    (r s : ℤ) (hr : n-a+2 ≤ r) (hs : n-a+2 ≤ s) :
    ((sequence F M).page r (by omega)).X (n-q,q) ≅
      ((sequence F M).page s (by omega)).X (n-q,q) :=
  let c := convergence F M a n
  c.diagonal q l u r hr ≪≫ (c.diagonal q l u s hs).symm
end Oka.Grauert.Hyper
