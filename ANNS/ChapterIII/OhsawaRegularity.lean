module

public import ANNS.ChapterIII.OhsawaDistribution

/-! # ANNS III.2.194. Correcting a smooth form by a Hilbert space solution produces a holomorphic form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2880000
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
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L
variable (g : Fundamental.Metric b) (h : L.data.Metric) (k : N.data.Metric)
variable {s : X → ℝ} {t : ℝ} (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0)
    (ht : 0 < t)
open LocalDolbeault DisplayProbe DisplayProbe.ChernPart
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem corrected (u : L.data.Form ⊤ p 0) (f : L2Forms g h p 0)
    (e : (f,embed g h p 1 (asTest (L.data.dbar ⊤ p 0 u))) ∈
      (Hodge.dolbeault g h p 0).graph) :
    ∃ w : L.data.Kernel ⊤ p, embed g h p 0 (asTest (u - w.val)) = f := by
  let T := L.data.embedForm ⊤ p 0 u - asDistribution g h p 0 f
  have ht : L.data.currentDbar ⊤ p 0 T = 0 := by
    unfold T
    rw [map_sub,embedForm_dbar,distribution_graph g h g.complete_compact e,
      asDistribution_test,asTest_form,sub_self]
  obtain ⟨w,⟨hw,eq⟩,_⟩ := L.data.current_kernel_zero T ht
  refine ⟨⟨w,hw⟩,distribution_injective g h p 0 ?_⟩
  change asDistribution g h p 0 (embed g h p 0 (asTest (u - w))) = _
  rw [asDistribution_test,asTest_form,map_sub,eq]
  exact sub_sub_cancel _ _

theorem cutoff_correction (v : L.data.Kernel U p) (f : L2Forms g h p 0)
    (e : (f,embed g h p 1 (error d z ht v)) ∈ (Hodge.dolbeault g h p 0).graph) :
    ∃ w : L.data.Kernel ⊤ p, embed g h p 0 (asTest (truncate d z ht v.val - w.val)) = f :=
  corrected g h _ f e

end ANNS.ChapterIII.Ohsawa
