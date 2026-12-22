module

public import Oka.HyperLayer
public import Oka.DerivedWindow

/-! Long exact cohomology for the bounded-below right derived functor and the associated short exact sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated Oka.Grauert.Horseshoe
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _)

abbrev boundary (n m : ℤ) (e : n+1 = m) :
    (derivedH F n).obj T.obj₃ ⟶ (derivedH F m).obj T.obj₁ :=
  (derivedH F 0).homologySequenceδ T n m e

include hT

theorem exact₁ (n m : ℤ) (e : n+1 = m) :
    ExactPair (boundary F T n m e) ((derivedH F m).map T.mor₁) :=
  ⟨(derivedH F 0).homologySequenceδ_comp T hT n m e,
    (derivedH F 0).homologySequence_exact₁ T hT n m e⟩

theorem exact₂ (n : ℤ) :
    ExactPair ((derivedH F n).map T.mor₁) ((derivedH F n).map T.mor₂) :=
  ⟨by rw [← Functor.map_comp,comp_distTriang_mor_zero₁₂ _ hT,Functor.map_zero],
    (derivedH F 0).homologySequence_exact₂ T hT n⟩

theorem exact₃ (n m : ℤ) (e : n+1 = m) :
    ExactPair ((derivedH F n).map T.mor₂) (boundary F T n m e) :=
  ⟨(derivedH F 0).comp_homologySequenceδ T hT n m e,
    (derivedH F 0).homologySequence_exact₃ T hT n m e⟩

def window (n : ℤ) : ShortComplex D :=
  ExactPair.window (exact₁ F T hT (n-1) n (by omega)) (exact₂ F T hT n)
    (exact₃ F T hT n (n+1) rfl)

theorem shortExact (n : ℤ) : (window F T hT n).ShortExact :=
  ExactPair.shortExact (exact₁ F T hT (n-1) n (by omega)) (exact₂ F T hT n)
    (exact₃ F T hT n (n+1) rfl)
end Oka.Grauert.Hyper
