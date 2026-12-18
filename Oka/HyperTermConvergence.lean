module

public import Oka.HyperTermStable

/-! Strong convergence for the first spectral sequence of hypercohomology, with arbitrary lower bound and no upper bound. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 153000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
open Filtration

variable [K.obj.IsStrictlyGE l]

def convergence (n : ℤ) :
    Convergence (sequence F K l) 0 n ((derivedH F (n+l)).obj (DerivedCategory.Plus.Q.obj K)) where
  obj q := stage (spectral F K) (n+l) (point l n q)
  emb q := inc (spectral F K) (n+l) (point l n q) ≫ (abutment F K (n+l)).hom
  mono _ := by infer_instance
  next q := rise (spectral F K) (n+l) (edge l n q)
  fac q := by rw [← assoc,rise_inc]
  zero q e := starts F K l n q e
  full q e := by let _ := exhausts F K l n q e; infer_instance
  gr q := grade (spectral F K) (n+l) (edge l n q)
  out q := proj (spectral F K) (n+l) (edge l n q)
  comp q := rise_proj _ _ _
  exact q := Filtration.exact _ _ _
  stable r q hr u v := stablePage F K l r n q hr u v

def stabilization (n q : ℤ) (g : 0 ≤ q) (h : q ≤ n)
    (r s : ℤ) (hr : n+2 ≤ r) (hs : n+2 ≤ s) :
    ((first F K l).page r (by omega)).X (n-q,q) ≅
      ((first F K l).page s (by omega)).X (n-q,q) :=
  let c := convergence F K l n
  c.diagonal q g h r (by omega) ≪≫ (c.diagonal q g h s (by omega)).symm
end Oka.Grauert.Hyper.Terms
