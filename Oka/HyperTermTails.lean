module

public import Oka.HyperTermBounds
public import Oka.HyperSpectralConvergence

/-! Vanishing at the two ends of the cochain filtration and identification of its total target. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 143000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
open Filtration

def abutment (n : ℤ) :
    total (spectral F K) n ≅ (derivedH F n).obj (DerivedCategory.Plus.Q.obj K) :=
  spectralIso F K Filtration.all n ≪≫ (derivedH F n).mapIso (wholeIso K)

theorem low (m n : ℤ) (h : n ≤ -m) :
    IsZero (((spectral F K).H n).obj (mk₁ (lo (m : EInt)))) :=
  let _ := piece_ge K m
  (below F _ (-m+1) n (by omega)).of_iso (spectralIso F K (lo m) n)

theorem high [K.obj.IsStrictlyGE l] (m n : ℤ) (h : -m < l) :
    IsZero (((spectral F K).H n).obj (mk₁ (hi (m : EInt)))) :=
  ((derivedH F n).map_isZero (piece_zero K l m h)).of_iso (spectralIso F K (hi m) n)

abbrev point (n q : ℤ) : EInt := (q-n-l : ℤ)

abbrev edge (n q : ℤ) : point l n q ⟶ point l n (q+1) :=
  homOfLE (by simp [point])

theorem starts (n q : ℤ) (e : q ≤ 0) :
    IsZero (stage (spectral F K) (n+l) (point l n q)) :=
  zero_stage _ _ (low F K (q-n-l) _ (by omega))

theorem exhausts [K.obj.IsStrictlyGE l] (n q : ℤ) (e : n < q) :
    IsIso (inc (spectral F K) (n+l) (point l n q)) :=
  full_stage _ _ (high F K l (q-n-l) _ (by omega))
end Oka.Grauert.Hyper.Terms
