module

public import ANNS.ChapterIII.SerreSmoothAction

/-! # ANNS III.2.132. The contraction with a single test column and its support -/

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
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)

open MeasureTheory OneOne Bidegree.FiberHodge HodgeVolume Dolbeault
open Bidegree.WithFrame.Connection
variable {d : A.Pure n} (g : Fundamental.Metric d)
variable (v : P.Form ⊤ p q) (i : Fin r) {η : Tests a.domain}

theorem partner_column (t : η ∈ forms (Test a.domain) a.dim k l) (j : Fin r) :
    (readLF D L k l (partnerInsert B D L a k l i η)).val (partnerChart B a) j =
      if j = i then includeForm a.domain η else 0 :=
  testInsert_column D L (partnerChart B a) i (η := η) t j

theorem inserted_wedge (t : η ∈ forms (Test a.domain) a.dim k l) :
    (B.flip.wedge v (readLF D L k l (partnerInsert B D L a k l i η))).val (partnerChart B a) =
      v.val ⟨a,le_top⟩ i * (show Local a.domain from includeForm a.domain η) := by
  let w := readLF D L k l (partnerInsert B D L a k l i η)
  let u : P.Inside ⊤ := ⟨a,le_top⟩
  change (∑ j, (show Local a.domain from v.val (B.flip.inside (B.inside u)) j) *
    (show Local a.domain from w.val (partnerChart B a) j)) = _
  rw [B.flip_column,Finset.sum_eq_single i]
  · unfold w
    rw [partner_column B D L a i t,ite_eq_left rfl]
  · intro j _ h
    unfold w
    rw [partner_column B D L a i t,ite_eq_right h,mul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem inserted_wedge_outside (η : Tests a.domain) (k l : ℕ) (x : X) (hx : x ∉ a.base) :
    Hodge.value g (B.flip.wedge v (readLF D L k l (partnerInsert B D L a k l i η))) x = 0 := by
  let w := readLF D L k l (partnerInsert B D L a k l i η)
  obtain ⟨c,hc⟩ := Hodge.inside Q (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  have he (j : Fin r) : Form.point w c.val x j = 0 :=
    testInsert_outside D L (partnerChart B a) i η k l c.val hc hx j
  change Hodge.value g (B.flip.wedge v w) x = 0
  simp only [Hodge.value_eq g _ c hc,localDensity,quotient,Partners.wedge,
    B.flip.localWedge_point v w c hc,he,mul_zero,Finset.sum_const_zero,map_zero,zero_div]

end ANNS.ChapterIII.SupportDuality

