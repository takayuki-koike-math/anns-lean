module

public import ANNS.ChapterIII.OhsawaCost
public import ANNS.ChapterIII.AtFibreCoordinates
public import ANNS.ChapterIII.L2GraphCurrent

/-! # ANNS III.2.195. Test forms, closed support and distributional solutions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)] {P : Presentation A V r}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {c : ℝ} {κ : X → ℝ} {K : Set X}

def support (v : Tests P p q) : Set X :=
  closure {x | ∃ (a : P.Inside ⊤) (z : a.val.domain),
    a.val.e.symm z = x ∧ values v.val a z ≠ 0}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem supported (v : Tests P p q) : Supported v.val (support v) := by
  intro a z hz
  exact by_contra fun e => hz (subset_closure ⟨a,z,rfl,e⟩)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem support_min (v : Tests P p q) (hv : Supported v.val K) (k : IsClosed K) :
    support v ⊆ K := by
  refine closure_minimal ?_ k
  rintro x ⟨a,z,rfl,hz⟩
  exact by_contra fun e => hz (hv a z e)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem compact_support (v : Tests P p q) : IsCompact (support v) := by
  obtain ⟨K,k,h⟩ := test_compact v
  exact k.of_isClosed_subset isClosed_closure (support_min v h k.isClosed)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem support_point (v : Tests P p q) (x : X) :
    atFibre g h p q x v ≠ 0 → x ∈ support v := by
  obtain ⟨a,ha⟩ := inside P (U:=⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have e : a.val.e.symm z = x := a.val.e.left_inv (a.val.source ha)
  rw [← e]
  exact fun hn => subset_closure ⟨a,z,rfl,fun he => hn ((atFibre_vanish g h v a z).mpr he)⟩

theorem test_data (v : Tests P p q) (hp : ∀ x ∈ support v, c ≤ κ x) :
    ∀ᵐ x ∂dV g, sectionOf g h (embed g h p q v) x ≠ 0 → c ≤ κ x := by
  filter_upwards [sectionOf_test g h v] with x e
  rw [e]
  exact fun hn => hp x (support_point g h v x hn)

theorem test_kernel (v : Tests P p q) (hv : testD P p q v = 0) :
    embed g h p q v ∈ (dolbeault g h p q).ker := by
  have e := smooth_in_domain g h v
  rw [hv,map_zero] at e
  exact graph_zero.mp e

open LocalDolbeault DisplayProbe DisplayProbe.ChernPart

theorem as_current (hc : g.Complete) (v : Tests P p (q+1)) {f : L2Forms g h p q}
    (hf : (f,embed g h p (q+1) v) ∈ (dolbeault g h p q).graph) :
    P.currentDbar ⊤ p q (asDistribution g h p q f) = P.embedForm ⊤ p (q+1) (testAsForm v) := by
  rw [distribution_graph g h hc hf,asDistribution_test]

end ANNS.ChapterIII.Ohsawa
