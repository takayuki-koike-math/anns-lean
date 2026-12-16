module

public import Oka.ParameterPower
public import Oka.ParameterCoherence

/-! Factoring multiplication through its sheaf image without any regularity assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Parameter
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (T : Thickening R A) (M : SheafOfModules.{0} R) (s : Coeff R ⊤)
variable {a b d : Coeff R ⊤} {U V W : Opens X} {x : X}


abbrev P := kernel (cokernel.π (times T M s))

abbrev inc : P T M s ⟶ M := kernel.ι (cokernel.π (times T M s))

abbrev onto : M ⟶ P T M s :=
  kernel.lift (cokernel.π (times T M s)) (times T M s) (cokernel.condition _)

instance epi_onto : Epi (onto T M s) :=
  (ShortComplex.exact_iff_epi_kernel_lift _).mp (ShortComplex.exact_cokernel _)

@[reassoc (attr := simp)]
theorem onto_inc : onto T M s ≫ inc T M s = times T M s :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
theorem inc_onto : inc T M s ≫ onto T M s = times T (P T M s) s := by
  rw [← cancel_mono (inc T M s),Category.assoc,onto_inc,natural]

theorem inc_zero : inc T M s ≫ cokernel.π (times T M s) = 0 :=
  kernel.condition _

abbrev sequence := ShortComplex.mk _ _ (inc_zero T M s)

theorem exact_sequence : (sequence T M s).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (inferInstanceAs (Mono (inc T M s)))
    (inferInstanceAs (Epi (cokernel.π (times T M s))))

theorem coherent (hM : Coherent R M) : Coherent R (P T M s) :=
  kernel_coherent (cokernel.π (times T M s)) hM (cokernel_coherent _ hM.1 hM)

theorem support : moduleSupport (P T M s) ⊆ moduleSupport M :=
  epi_support M (onto T M s)

end Oka.Grauert.Principal
