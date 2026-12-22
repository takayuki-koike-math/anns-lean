module

public import ANNS.ChapterIII.SerreInsertionChange
public import ANNS.ChapterIII.SerrePartnerDisplay
public import ANNS.ChapterIII.DistributionColumn

/-! # ANNS III.2.132. Partner frames convert inserted tests to the transpose change of columns. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
open Hodge Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)

omit [T2Space X] in
theorem send_type (h : a.base ≤ b.base) (i j : Fin r)
    {η : Tests a.domain} (t : η ∈ forms (Test a.domain) a.dim k l) :
    a.send b h i j η ∈ forms (Test b.domain) b.dim k l := by
  rw [Display.send,LinearMap.comp_apply,LinearMap.comp_apply]
  apply map_coefficients
  apply (pullTest_type _ _).mpr
  exact map_coefficients _ t

/-- The insertion lives in the partner display to match the distributional column. -/
def partnerInsert (k l : ℕ) (i : Fin r) : Tests a.domain →ₗ[ℂ] D.LF k l L :=
  testInsert D L ⟨B.display a,le_top⟩ k l i

theorem partner_here (i : Fin r) {η : Tests a.domain}
    (t : η ∈ forms (Test a.domain) a.dim k l)
    {x : X} (hx : x ∈ a.base) (j : Fin r) :
    atLF D L k l (B.display a) x j (partnerInsert B D L a k l i η) =
      if j = i then ev (a.e x) η else 0 := by
  rw [← include_ev]
  exact testInsert_here D L ⟨B.display a,le_top⟩ i (η := η) t hx j

theorem partner_changed (i : Fin r) {η : Tests a.domain}
    (t : η ∈ forms (Test a.domain) a.dim k l)
    {x : X} (hx : x ∈ a.base) (hb : x ∈ b.base) (j : Fin r) :
    atLF D L k l (B.display b) x j (partnerInsert B D L a k l i η) =
      a.coefficient b i j x • Bidegree.back (Jacobian.hol (b.coords a) (b.e x))
        (ev (a.e x) η) := by
  rw [← B.dual_change b a hb hx]
  exact atLF_inside D L ⟨B.display a,le_top⟩ i (η := η) t (B.display b) hb hx j

end ANNS.ChapterIII.SupportDuality

