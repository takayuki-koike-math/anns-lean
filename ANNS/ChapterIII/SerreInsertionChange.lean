module

public import ANNS.ChapterIII.SerreReadCurrent
public import ANNS.ChapterIII.DisplayTestEvaluation

/-! # ANNS III.2.132. Changing the display of a single test insertion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
variable [T2Space X] (L : CompactExhaustion X) {p q : ℕ}
    (a : P.Inside ⊤)
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame

variable {η : Tests a.val.domain} (i : Fin r)

theorem atLF_inside (hη : η ∈ forms (Test a.val.domain) a.val.dim p q)
    (c : P.Display) {x : X} (hx : x ∈ c.base) (ha : x ∈ a.val.base) (j : Fin r) :
    atLF C L p q c x j (testInsert C L a p q i η) =
      c.coefficient a.val j i x •
        Bidegree.back (Jacobian.hol (c.coords a.val) (c.e x)) (ev (a.val.e x) η) := by
  change Form.point (readLF C L p q (testInsert C L a p q i η)) _ _ _ = _
  rw [Form.point_change _ c a.val hx ha trivial]
  change ∑ t, c.coefficient a.val j t x •
    Bidegree.back (Jacobian.hol (c.coords a.val) (c.e x))
      (atLF C L p q a.val x t (testInsert C L a p q i η)) = _
  rw [Finset.sum_eq_single i]
  · rw [testInsert_here C L a i hη ha,ite_eq_left rfl,include_ev]
  · intro t _ ht
    rw [testInsert_here C L a i hη ha,ite_eq_right ht,map_zero,smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem atLF_ext {u v : C.LF p q L}
    (h : ∀ c : P.Display, ∀ x ∈ c.base, ∀ i, atLF C L p q c x i u = atLF C L p q c x i v) :
    u = v :=
  readLF_injective C L (Form.point_ext fun c x hx _ t => h c x hx t)

theorem atLF_ext_inside {u v : C.LF p q L}
    (h : ∀ x ∈ a.val.base, ∀ i, atLF C L p q a.val x i u = atLF C L p q a.val x i v)
    (e : ∀ c : P.Display, ∀ x ∈ c.base, x ∉ a.val.base →
      ∀ i, atLF C L p q c x i u = atLF C L p q c x i v) : u = v := by
  apply atLF_ext C L
  intro c x hx i
  by_cases ha : x ∈ a.val.base
  · change Form.point (readLF C L p q u) _ _ _ = Form.point (readLF C L p q v) _ _ _
    rw [Form.point_change _ c a.val hx ha trivial,Form.point_change _ c a.val hx ha trivial]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z => c.coefficient a.val i j x •
      Bidegree.back (Jacobian.hol (c.coords a.val) (c.e x)) z) (h x ha j)
  exact e c x hx ha i

end ANNS.ChapterIII.SupportDuality


