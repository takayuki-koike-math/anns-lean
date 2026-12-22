module

public import ANNS.ChapterIII.OhsawaStarKernel
public import ANNS.ChapterIII.NadelClosedField
public import ANNS.ChapterIII.NadelFieldUnique

/-! # ANNS III.2.192. Propagation of almost everywhere identities by connected open neighborhoods. -/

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

omit [BorelSpace X] [T2Space X] in
theorem propagate_ae [PreconnectedSpace X] {D : X → Prop} {μ : Measure X}
    (a : ∀ x, ∃ V : Opens X, x ∈ V ∧ ∀ T : Opens X, ((V : Set X) ∩ T).Nonempty →
      (∀ᵐ y ∂μ.restrict (T : Set X), D y) → ∀ᵐ y ∂μ.restrict (V : Set X), D y)
    (t : (U : Set X).Nonempty) (w : ∀ᵐ y ∂μ.restrict (U : Set X), D y) :
    ∀ᵐ y ∂μ, D y := by
  let S := {x | ∃ V : Opens X, x ∈ V ∧ ∀ᵐ y ∂μ.restrict (V : Set X), D y}
  have op : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨V,hv,d⟩
    exact ⟨V,fun y hy => ⟨V,hy,d⟩,V.isOpen,hv⟩
  have cl : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨V,hv,h⟩ := a x
    obtain ⟨y,hy,W,hw,d⟩ := mem_closure_iff.mp hx V V.isOpen hv
    exact ⟨V,hv,h W ⟨y,hy,hw⟩ d⟩
  obtain ⟨x,hx⟩ := t
  have eq := IsClopen.eq_univ (show IsClopen S from ⟨cl,op⟩) ⟨x,U,hx,w⟩
  have all : ∀ y, y ∈ S := fun y => eq.symm ▸ mem_univ y
  unfold S at all
  simp only [mem_ofPred_eq] at all
  choose V hv h using all
  obtain ⟨I,hi,hc⟩ := isLindelof_univ.elim_countable_subcover
    (fun y => (V y : Set X)) (fun y => (V y).isOpen) (fun y _ => mem_iUnion.mpr ⟨y,hv y⟩)
  rw [← Measure.restrict_univ (μ := μ)]
  exact ae_restrict_of_ae_restrict_of_subset hc
    ((ae_restrict_biUnion_iff _ hi D).mpr fun y _ => h y)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem connected_frame (P : Presentation A V 1) (x : X) :
    ∃ a : P.Display, x ∈ a.base ∧ _root_.IsPreconnected (a.domain : Set (H a.dim)) := by
  obtain ⟨a,hx⟩ := P.displays_cover x
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp a.domain.isOpen _ (a.to_domain hx)
  let B := Metric.ball (a.e x) ε
  let W : Opens X := ⟨a.e.source ∩ a.e ⁻¹' B,a.e.isOpen_inter_preimage Metric.isOpen_ball⟩
  refine ⟨a.cut W,⟨hx,a.source hx,Metric.mem_ball_self he⟩,?_⟩
  have eq : ((a.cut W).domain : Set (H (a.cut W).dim)) = B := by
    ext z
    change z ∈ a.e.target ∧ (a.e.symm z ∈ a.base ∧ a.e.symm z ∈ a.e.source ∧
      a.e (a.e.symm z) ∈ B) ↔ z ∈ B
    refine ⟨fun h => a.e.right_inv h.1 ▸ h.2.2.2,fun h => ?_⟩
    have hz := hb h
    exact ⟨hz.1,hz.2,a.e.map_target hz.1,by rwa [a.e.right_inv hz.1]⟩
  rw [eq]
  exact (convex_ball _ _).isPreconnected

end ANNS.ChapterIII.Ohsawa.Hartogs


