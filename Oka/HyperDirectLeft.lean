module

public import Oka.HyperFlasque
public import Oka.CechColumns
public import Oka.RingedArrowScalars
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! Direct image of module sheaves is left exact for any morphism of ringed spaces. -/

@[expose] public section
noncomputable section
open Set TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.Grauert Oka Oka.Grauert.Ringed Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Arrow R S f)
variable (T : ShortComplex (SheafOfModules.{0} R))
variable (U : Opens X)

theorem direct_left : PreservesFiniteLimits (direct σ) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro C e
  constructor
  · apply (Transfer.exact_iff _).mpr
    intro V s h
    let T := C.map (SheafOfModules.toSheaf R)
    have a := under_exact e
    obtain ⟨t,ht⟩ := TopCat.Sheaf.sections_exact_of_left_exact (X := TopCat.of X)
      (U := pre f V) (S := T) a.exact a.mono_f
      (show Cartan.ASec T.X₂ (pre f V) from upstairs σ C.X₂ V s) h
    intro x hx
    refine ⟨V,le_rfl,hx,(upstairs σ C.X₁ V).symm t,?_⟩
    rw [rst_id]
    exact ht
  · constructor
    intro Z g h w
    ext V s
    exact Cech.inj e.mono_f (pre f V.unop)
      (congrArg (fun k => action k V.unop s) w)

def directZero : (direct σ).rightDerived 0 ≅ direct σ :=
  let _ := direct_left σ
  (direct σ).rightDerivedZeroIsoSelf
end Oka.Grauert.Hyper
