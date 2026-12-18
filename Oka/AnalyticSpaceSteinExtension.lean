module

public import Oka.AnalyticSpaceUnitClosed
public import Oka.CoherentMaps
public import Oka.SteinSolve

/-! Cartan B gives global lifting for coherent epimorphisms, and extension from every closed immersion in a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence ComplexStalk StalkModule
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]

theorem lift_sections (H : IsStein X.A) {M N : SheafOfModules.{0} X.R}
    (f : M ⟶ N) [hf : Epi f] (m : Coherent X.R M) (n : Coherent X.R N) :
    Function.Surjective (action f ⊤) := by
  let L := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have ex : L.ShortExact :=
    ShortComplex.ShortExact.mk' (L.exact_of_f_is_kernel (kernelIsKernel f))
      (inferInstanceAs (Mono (kernel.ι f))) hf
  exact Cartan.lift_of_vanish (under_exact ex)
    (X.T.theoremB H (kernel_coherent f m n) Nat.one_pos)

theorem ClosedImmersion.extend {f : X ⟶ Y} (h : ClosedImmersion f) (H : IsStein Y.A) :
    Function.Surjective (Transfer.pull f.lift.σ ⊤) := by
  have _ := UnitMap.epi_of_immersion f h
  exact lift_sections H (UnitMap.arrow f) Y.coherent (ProperImage.coherent f h.proper)
end Oka.Grauert.AnalyticSpace
