module

public import ANNS.ChapterIII.OhsawaStarLimit

/-! # ANNS III.2.192. Every harmonic obstruction has an equally large weakly holomorphic star. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

variable {i : ℕ} {d : X → ℝ} {u : L2Forms g h n (q+1)}

theorem harmonic_star (cpl : g.Complete) (kg : g.Kahler)
    (w : Bounds g h n (q+1) d) (r : ∀ x, 0 ≤ d x) (e : n-(q+1) = i)
    (hu : (u,0) ∈ (Hodge.dolbeault g h n (q+1)).graph)
    (hz : (u,0) ∈ (Hodge.dolbeault g h n q).adjoint.graph) :
    ∃ v : L2Forms g h i 0, ‖v‖ = ‖u‖ ∧
      (v,0) ∈ (Hodge.dolbeault g h i 0).graph ∧
      ∀ᵐ x ∂dV g, 0 < d x → sectionOf g h v x = 0 := by
  obtain ⟨a,t,y,z⟩ := simultaneous_dolbeault g h cpl hu hz
  obtain ⟨v,s,eq⟩ := star_limit g e (Nat.sub_self n) t
  have ha := star_decay g kg w r e (Nat.sub_self n) y z
  refine ⟨v,eq,?_,?_⟩
  · have hc : IsClosed ((Hodge.dolbeault g h i 0).graph : Set (L2Forms g h i 0 × L2Forms g h i (0+1))) :=
      dolbeault_closed g h i 0
    exact hc.mem_of_tendsto (s.prodMk_nhds ha)
      (Eventually.of_forall fun _ => smooth_in_domain g h _)
  filter_upwards [star_norm_ae g e (Nat.sub_self n) t s,harmonic_patch g cpl kg w r hu hz]
    with x he hx
  intro a
  rw [← norm_eq_zero,he,hx a,norm_zero]

end ANNS.ChapterIII.Ohsawa.Hartogs

