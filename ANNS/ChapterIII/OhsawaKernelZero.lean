module

public import ANNS.ChapterIII.OhsawaFrameZero

/-! # ANNS III.2.192. Triviality of the harmonic obstruction on the connected complete manifold. -/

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

theorem weak_identity [PreconnectedSpace X] (cpl : g.Complete) {u : L2Forms g h p 0}
    (hu : (u,0) ∈ (Hodge.dolbeault g h p 0).graph)
    (hw : (W : Set X).Nonempty)
    (hz : ∀ᵐ y ∂dV g, y ∈ W → sectionOf g h u y = 0) : u = 0 := by
  have he : ∀ᵐ y ∂dV g, sectionOf g h u y = 0 := by
    refine propagate_ae ?_ hw ((ae_restrict_iff' W.isOpen.measurableSet).mpr hz)
    intro x
    obtain ⟨a,ha,hc⟩ := connected_frame P x
    exact ⟨a.base,ha,fun _ => zero_on_frame g cpl hu a hc⟩
  have t := sectionOf_test g h (0 : Tests P p 0)
  simp only [map_zero] at t
  refine (represents_eq_iff g h (sectionOf_rep g h u) (sectionOf_rep g h 0)).mpr ?_
  filter_upwards [he,t] with x hx ht
  exact hx.trans ht.symm

theorem kernel_zero [PreconnectedSpace X] (cpl : g.Complete) (kg : g.Kahler)
    {d : X → ℝ} (w : Bounds g h n (q+1) d) (r : ∀ x, 0 ≤ d x)
    (hw : (W : Set X).Nonempty) (hd : ∀ x ∈ W, 0 < d x)
    {u : L2Forms g h n (q+1)}
    (hu : (u,0) ∈ (Hodge.dolbeault g h n (q+1)).graph)
    (hz : (u,0) ∈ (Hodge.dolbeault g h n q).adjoint.graph) : u = 0 := by
  obtain ⟨v,e,a,b⟩ := harmonic_star g cpl kg w r rfl hu hz
  have h0 : v = 0 := by
    refine weak_identity g cpl a hw ?_
    filter_upwards [b] with x hx
    exact fun i => hx (hd x i)
  rw [← norm_eq_zero,← e,h0,norm_zero]

theorem patch_kernel [PreconnectedSpace X] (cpl : g.Complete) (kg : g.Kahler)
    (e : q+1 ≤ n) (w : PatchWeight g e χ)
    {u : L2Forms g (weightedMetric b w.smooth) n (q+1)}
    (hu : (u,0) ∈ (Hodge.dolbeault g (weightedMetric b w.smooth) n (q+1)).graph)
    (hz : (u,0) ∈ (Hodge.dolbeault g (weightedMetric b w.smooth) n q).adjoint.graph) :
    u = 0 := by
  obtain ⟨W,hw,hd⟩ := w.open_positive g e
  exact kernel_zero g cpl kg (top_bounds g _ e) w.nonneg hw hd hu hz

end ANNS.ChapterIII.Ohsawa.Hartogs
