module

public import Oka.FlatRowEquations

/-! Image factorizations for maps of coherent sheaves and their short exact sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N L : SheafOfModules.{0} R} {n m : ℕ}

abbrev coherentImage (a : M ⟶ N) := kernel (cokernel.π a)
abbrev imageFactor (a : M ⟶ N) : M ⟶ coherentImage a :=
  kernel.lift _ a (cokernel.condition a)
abbrev imageInclusion (a : M ⟶ N) : coherentImage a ⟶ N := kernel.ι _

theorem epi_imageFactor (a : M ⟶ N) : Epi (imageFactor a) :=
  (ShortComplex.exact_iff_epi_kernel_lift _).mp (ShortComplex.exact_cokernel a)

theorem imageFactor_inclusion (a : M ⟶ N) : imageFactor a ≫ imageInclusion a = a :=
  kernel.lift_ι _ _ _

theorem coherentImage_coherent (a : M ⟶ N) (hM : Coherent R M) (hN : Coherent R N) :
    Coherent R (coherentImage a) :=
  kernel_coherent _ hN (cokernel_coherent _ hM.1 hN)

theorem epi_sequence (a : M ⟶ N) [Epi a] :
    (ShortComplex.mk _ _ (kernel.condition a)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel a)
    (inferInstanceAs (Mono (kernel.ι a))) (inferInstanceAs (Epi a))
end Oka.Grauert.Perfect
