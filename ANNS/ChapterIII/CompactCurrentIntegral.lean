module

public import ANNS.ChapterIII.CurrentPairingRefinement
public import ANNS.ChapterIII.CurrentActionExterior

/-! # ANNS III.2.146. Integration of compactly supported currents against arbitrary smooth forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

include b in
theorem Weights.by_parts (w : Weights P) {T : Forms P k} (hT : Carries T K)
    (hk : IsCompact K) (hw : K ⊆ w.region) (α : P.BaseForm ⊤) :
    w.applyTo (differential P k T) α = (-1:ℂ)^(k+1) * w.applyTo T α.exterior := by
  obtain ⟨v,hv,hs⟩ := Weights.exists_inside P b hk isOpen_interior hw
  rw [w.refine_eq v hT hk hv hs α.exterior]
  unfold Weights.applyTo
  simp_rw [fun i => action_exterior (w.chart i) T (w.carried α i) (w.compact i) (w.sub i)]
  rw [← Finset.mul_sum]
  exact congrArg (_ * ·) (w.assemble v hT hk hv hs _ (fun i =>
    (w.carried α i).exterior (w.compact i).isClosed) (fun a _ => w.deriv_sum a α))

include b in
theorem supported_weights (T : Forms P k) (ht : T ∈ Compact.dist P k) :
    ∃ w : Weights P, ∃ K : Set X,IsCompact K ∧ Carries T K ∧ K ⊆ w.region := by
  obtain ⟨K,hk,hT⟩ := ht
  obtain ⟨w,hw,_⟩ := Weights.exists_inside P b hk isOpen_univ (subset_univ K)
  exact ⟨w,K,hk,hT,hw⟩

/-- Geometric normalization converts the coefficient of positive complex volume
to Lebesgue density on the real coordinate space. -/
def pair (T : Forms P k) (ht : T ∈ Compact.dist P k) (α : P.BaseForm ⊤) : ℂ :=
  2^n * (supported_weights b T ht).choose.applyTo T α

theorem pair_eq (T : Forms P k) (ht : T ∈ Compact.dist P k)
    (hT : Carries T K) (hk : IsCompact K) (w : Weights P) (hw : K ⊆ w.region)
    (α : P.BaseForm ⊤) :
    pair b T ht α = 2^n * w.applyTo T α := by
  obtain ⟨J,hj,hT',hv⟩ := (supported_weights b T ht).choose_spec
  obtain ⟨u,hu,_⟩ := Weights.exists_inside P b (hk.union hj) isOpen_univ (subset_univ _)
  exact congrArg ((2:ℂ)^n * ·)
    (((supported_weights b T ht).choose.independent u b hT' hj hv
      (subset_union_right.trans hu) α).trans
      (w.independent u b hT hk hw (subset_union_left.trans hu) α).symm)

/-- No compact support is required of the second argument. -/
theorem stokes (T : Forms P k) (ht : T ∈ Compact.dist P k) (α : P.BaseForm ⊤) :
    pair b (differential P k T) (Compact.dist_d P ht) α =
      (-1:ℂ)^(k+1) * pair b T ht α.exterior := by
  obtain ⟨w,K,hk,hT,hw⟩ := supported_weights b T ht
  rw [pair_eq b _ _ hT.diff hk w hw,pair_eq b _ _ hT hk w hw,
    w.by_parts b hT hk hw,mul_left_comm]

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing