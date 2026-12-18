module

public import Oka.PivotSplit
public import Oka.DegreeMatrix

/-! The minimum test for the numerical function on a reduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {g : Y → Prop} {w : Y → ℤ}

variable {D}
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable (hD : ∀ V, Function.Injective (D.map V))
include hc hD

theorem MatrixTest.of_minimum (r : MatrixTest D g w p)
    (m : ∀ᶠ y in 𝓝 p, w p ≤ w y) : g p := by
  obtain ⟨U,hp,I,J,fI,fJ,v,z,h⟩ := r
  apply (h p hp).1.mpr
  let _ := StalkRing.ring D p
  intro hu
  apply Split.lift
  apply split_of_rank D c b hc hD v hu
  filter_upwards [m,U.isOpen.mem_nhds hp] with y hy hu
  have e := (h p hp).2
  have t := (h y hu).2
  omega

theorem MatrixTest.iff_constant (hr : Coherent S (SheafOfModules.unit S))
    (r : MatrixTest D g w p) :
    g p ↔ ∀ᶠ y in 𝓝 p, w y = w p :=
  ⟨fun t => (r.near c b hc hr t).mono fun _ h => h.2,
   fun h => r.of_minimum c b hc hD (h.mono fun _ t => t.ge)⟩
end Oka.Grauert.Perfect
