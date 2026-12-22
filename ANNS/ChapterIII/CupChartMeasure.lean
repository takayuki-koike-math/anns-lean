module

public import ANNS.ChapterIII.CupChangeVariables
public import ANNS.ChapterIII.DisplayNullTransfer

/-! # ANNS III.2, (202)–(203). Signed simplex periods equal Hodge integrals on their images -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

open ComplexGeometry.Atlas.Paired
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open ComplexGeometry.HodgeVolume
open Bidegree.FiberHodge

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

theorem chart_image (α : P.BaseForm ⊤) (a : P.Display)
    (hf : ContinuousOn s (simplex p)) (ha : Fits s a.base) :
    (∫ x in s '' simplex p, Hodge.value g α x ∂dV g) =
      ∫ z in (a.e ∘ s) '' simplex p, 2 ^ a.dim *
        Bidegree.density a.dim (Bidegree.evaluate a.domain z (α.val ⟨a,le_top⟩)) := by
  have hc := (simplex_isCompact p).image_of_continuousOn hf
  have hs : s '' simplex p ⊆ a.e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact a.source (ha hx)
  rw [integral_subset g a.admitted hc.measurableSet hs
    (Hodge.value_continuous g α).stronglyMeasurable,
    ← a.e.image_eq_target_inter_inv_preimage hs,image_comp]
  apply setIntegral_congr_fun (measurable_image a.e hc.measurableSet hs)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact Hodge.cancel_volume g α ⟨a,le_top⟩ (a.to_domain (ha hx))

namespace Diagram
variable {Y : SSet.{0}} (D : Diagram A Y)

theorem cell_integral (c : D.Charted) (α : P.BaseForm ⊤) (x : Y _⦋p⦌)
    (a : P.Display) (ha : Fits (D.param x) a.base)
    (hi : InjOn (D.param x) (simplex p)) {o : ℤ} (hu : o = 1 ∨ o = -1)
    (ho : Oriented (a.e ∘ D.param x) o) :
    (∫ y in (D.param x) '' simplex p,Hodge.value g α y ∂dV g) = o • D.periods p α x := by
  rw [chart_image g α a (D.continuous c) ha,D.periods_eq x ⟨a,le_top⟩ ha]
  exact signed_integral ((D.smooth x).display _ ha)
    (a.e.injOn.comp hi (fun _ hx => a.source (ha hx))) hu ho _

end Diagram

end ANNS.ChapterIII.IntersectionCup
