module

public import Oka.HyperTermTails

/-! Explicit page bounds for the associated graded of the cochain filtration in total degree n+l. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
open Filtration

def limitIso (X : Abelian.SpectralObject D EInt) (r n q : ℤ) (hr : 1 ≤ r)
    (u : IsZero ((X.H (n+l+1)).obj (mk₁ (lo (q-n-l-r+1 : ℤ)))))
    (v : IsZero ((X.H (n+l-1)).obj (mk₁ (hi (q-n-l+r : ℤ))))) :
    (((X.spectralSequence (core l)).page r hr).X (n-q,q)) ≅
      grade X (n+l) (edge l n q) := by
  let a : EInt := (q-n-l-r+1 : ℤ)
  let b := point l n q
  let c := point l n (q+1)
  let d : EInt := (q-n-l+r : ℤ)
  have e : a ≤ b := by simp [a,b,point]; omega
  have f : b ≤ c := leOfHom (edge l n q)
  have g : c ≤ d := by simp [c,d,point]; omega
  exact X.spectralSequencePageXIso (core l)
    r hr (n-q,q) a b c d (by dsimp [core,a]; lia +mbtc)
      (by dsimp [core,b,point]; lia +mbtc) (by dsimp [core,c,point]; lia +mbtc)
      (by dsimp [core,d]; lia +mbtc) (n+l-1) (n+l) (n+l+1) (by simp [core]) ≪≫
    (X.isoMapFourδ₁Toδ₀' ⊥ a b c d bot_le e f g (n+l-1) (n+l) (n+l+1) u).symm ≪≫
    X.isoMapFourδ₄Toδ₃' ⊥ b c d ⊤ bot_le f g le_top (n+l-1) (n+l) (n+l+1) v

def stablePage [K.obj.IsStrictlyGE l] (r n q : ℤ) (hr : 2 ≤ r)
    (u : q-r+2 ≤ 0) (v : n-q < r) :
    ((sequence F K l).page r hr).X (n-q,q) ≅
      grade (spectral F K) (n+l) (edge l n q) :=
  limitIso l (spectral F K) r n q (by omega)
    (low F K _ _ (by omega)) (high F K l _ _ (by omega))
end Oka.Grauert.Hyper.Terms
