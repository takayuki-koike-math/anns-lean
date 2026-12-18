module

public import Oka.SubspaceQuotient

/-! The kernel on global sections of any sheaf map with coherent domain is saturated, without a Stein hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (b : Atlas B) (k : Coherent S M)
include D b c k

theorem saturated_kernel (a : M ⟶ N) :
    Saturation.Saturated (LinearMap.ker (action a ⊤)) := by
  let P := LinearMap.ker (action a ⊤)
  refine le_antisymm ?_ (Saturation.unit _)
  intro s hs
  rw [LinearMap.mem_ker]
  apply FormalLifts.vanishes c
  intro y hy
  let _ := structureAt c M y
  let _ := structureAt c N y
  have t : Saturation.localSpan c P y ≤ LinearMap.ker (FormalComparison.linear c y a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change ComplexStalk.morph c y a (ComplexStalk.germ c M hy x.val) = 0
    rw [ComplexStalk.morph_germ,show action a ⊤ x.val = 0 from x.property,ComplexStalk.at_zero]
  rw [← ComplexStalk.morph_germ]
  exact t (((Saturation.mem D c P b k s).mp hs) y)
end Oka.Grauert.Restriction
