module

public import ANNS.ChapterIII.OhsawaKernelZero

/-! # ANNS III.2.192. Closed forms are limits of derivatives of compact tests, without a closed range assertion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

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
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure
open DisplayProbe
variable {U W : Opens X}

def TestExact {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric) (p q : ℕ) : Prop :=
  (Hodge.dolbeault g h p (q+1)).ker ≤
    ((embed g h p (q+1)).comp (testD P p q)).range.topologicalClosure

theorem exact_of_harmonic_zero (cpl : g.Complete)
    (zero : ∀ u : L2Forms g h p (q+1),
      (u,0) ∈ (Hodge.dolbeault g h p (q+1)).graph →
      (u,0) ∈ (Hodge.dolbeault g h p q).adjoint.graph → u = 0) :
    TestExact g h p q := by
  let R := ((embed g h p (q+1)).comp (testD P p q)).range
  let S := Hodge.dolbeault g h p (q+1)
  have hR : R ≤ S.ker := by
    rintro _ ⟨w,rfl⟩
    exact dolbeault_complex g h p q
      (by obtain ⟨v,_,e⟩ := LinearPMap.mem_graph_iff _ |>.mp (smooth_in_domain g h w)
          exact ⟨v,e⟩)
  have hC : R.topologicalClosure ≤ S.ker :=
    R.topologicalClosure_minimal hR (Operator.isClosed_ker S (dolbeault_closed g h p (q+1)))
  let : CompleteSpace R.topologicalClosure := R.isClosed_topologicalClosure.completeSpace_coe
  intro u hu
  obtain ⟨v,hv,z,hz,w⟩ := R.topologicalClosure.exists_add_mem_mem_orthogonal u
  have he : z = 0 := by
    refine zero z (graph_zero.mpr ?_) ?_
    · rw [w] at hu
      exact (S.ker.add_mem_iff_right (hC hv)).mp hu
    rw [adjoint_of_complete g h cpl,(dolbeaultPair g h p q).dual.maximal_graph
      (embed_dense g h p q)]
    intro t
    change ⟪embed g h p q t,(0 : L2Forms g h p q)⟫_ℂ =
      ⟪embed g h p (q+1) (testD P p q t),z⟫_ℂ
    rw [inner_zero_right]
    exact ((R.topologicalClosure.mem_orthogonal z).mp hz _
      (R.le_topologicalClosure ⟨t,rfl⟩)).symm
  rw [w,he,add_zero]
  exact hv

theorem patch_exact [PreconnectedSpace X] (cpl : g.Complete) (kg : g.Kahler)
    (e : q+1 ≤ n) (w : PatchWeight g e χ) :
    TestExact g (weightedMetric b w.smooth) n q :=
  exact_of_harmonic_zero g cpl fun _ => patch_kernel g cpl kg e w

end ANNS.ChapterIII.Ohsawa.Hartogs
