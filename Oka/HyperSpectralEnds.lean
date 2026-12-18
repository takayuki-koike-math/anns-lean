module

public import Oka.HyperFiltrationLimit

/-! The lower and upper endpoints of the filtration of a bounded-below right derived functor. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper.Filtration
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 143000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (M : DerivedCategory.Plus C)

def abutment (n : ℤ) :
    total (spectral F M) n ≅ (derivedH F n).obj M :=
  spectralIso F M Filtration.all n

theorem empty_band (a : ℤ) [M.IsGE a] (q : ℤ) (e : q ≤ a) (n : ℤ) :
    IsZero (((spectral F M).H n).obj (mk₁ (lo q))) := by
  have z : IsZero (band M (lo q)) := by
    let _ := DerivedCategory.Plus.TStructure.t.isGE_of_ge M q a e
    exact DerivedCategory.Plus.TStructure.t.isZero_truncLT_obj_of_isGE q M
  exact ((derivedH F n).map_isZero z).of_iso (spectralIso F M (lo q) n)

theorem above_band (q n : ℤ) (e : n < q) :
    IsZero (((spectral F M).H n).obj (mk₁ (hi q))) := by
  have : (band M (hi q)).IsGE q :=
    DerivedCategory.Plus.TStructure.t.isGE_truncGE_obj M q q le_rfl
  exact (below F _ q n e).of_iso (spectralIso F M (hi q) n)

theorem starts (a : ℤ) [M.IsGE a] (q n : ℤ) (e : q ≤ a) :
    IsZero (stage (spectral F M) n q) :=
  zero_stage _ _ (empty_band F M a q e n)

theorem exhausts (q n : ℤ) (e : n < q) :
    IsIso (inc (spectral F M) n q) :=
  full_stage _ _ (above_band F M q n e)

def stablePage (a : ℤ) [M.IsGE a] (r p q : ℤ) (hr : 2 ≤ r)
    (l : q-r+2 ≤ a) (h : p < r) :
    ((sequence F M).page r hr).X (p,q) ≅ grade (spectral F M) (p+q) (sliceArrow q) :=
  limitIso _ _ _ _ hr (empty_band F M a _ l _) (above_band F M _ _ (by omega))
end Oka.Grauert.Hyper
