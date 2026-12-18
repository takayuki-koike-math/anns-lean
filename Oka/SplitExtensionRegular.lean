module

public import Oka.SplitExtensionLinear
public import Oka.ParameterComparison

/-! An element regular on the base ring and the module remains regular on the structure sheaf of the split extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections Cartan
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U W P Q : Opens X} {x : X} {I : Type}

theorem multiply_injective (z : Coeff R U)
    (h : Function.Injective (fun a : Coeff R U => z * a))
    (w : Function.Injective (fun t : Sec M U => z • t)) :
    Function.Injective (fun s : Pair T M U => incl T M U z * s) := by
  intro s t e
  apply Pair.ext
  · exact h (congrArg (proj T M U) e)
  apply w
  exact (mult T M z s).symm.trans ((congrArg (fun x : Pair T M U => x.snd) e).trans
    (mult T M z t))

theorem regular (m : M.IsFiniteType) (z : Coeff R ⊤)
    (h : Mono (Parameter.times T (SheafOfModules.unit R) z)) (w : Mono (Parameter.times T M z)) :
    Mono (Parameter.times (thickening T M m) (SheafOfModules.unit (sheaf T M))
      (incl T M ⊤ z)) := by
  apply (SheafOfModules.forget (sheaf T M)).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U
  change Function.Injective (fun t : Pair T M U.unop =>
    cut T M le_top (incl T M ⊤ z) * t)
  rw [cut_incl]
  exact multiply_injective T M _ (Cech.inj h _) (Cech.inj w _)
end Oka.Grauert.SplitExtension
