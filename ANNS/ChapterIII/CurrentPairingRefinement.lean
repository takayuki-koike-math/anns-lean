module

public import ANNS.ChapterIII.CurrentPairingSplit

/-! # ANNS III.2.146. Independence of the chart weights and support neighborhoods -/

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
    {P : Presentation A V r} (a b : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

namespace Weights
variable (w v : Weights P) {T : Forms P k}

theorem piece_at (α : P.BaseForm ⊤) (i : w.I) {z : H a.dim} (hz : z ∈ a.domain) :
    evaluate a.domain z (read a (w.piece α i)) =
      w.f i (a.e.symm z) • evaluate a.domain z (read a α) :=
  scale_apply α (w.smooth i) ⟨a,le_top⟩ hz

theorem piece_sum (α : P.BaseForm ⊤) {z : H a.dim} (hz : z ∈ a.domain)
    (h : a.e.symm z ∈ w.region) :
    evaluate a.domain z (read a α) = ∑ i,evaluate a.domain z (read a (w.piece α i)) := by
  simp only [w.piece_at a α _ hz,← Finset.sum_smul,w.sum h,one_smul]

theorem deriv_sum (α : P.BaseForm ⊤) {z : H a.dim} (hz : z ∈ a.domain)
    (h : a.e.symm z ∈ w.region) :
    evaluate a.domain z (read a α.exterior) =
      ∑ i,evaluate a.domain z (read a (w.piece α i).exterior) := by
  change evaluate a.domain z (d (direction a.domain) (read a α)) =
    ∑ i,evaluate a.domain z (d (direction a.domain) (read a (w.piece α i)))
  rw [← map_sum,← map_sum]
  apply FiberHodge.exterior_congr hz
  filter_upwards [a.domain.isOpen.eventually_mem hz,(a.e.continuousAt_symm hz.1).eventually
    (isOpen_interior.eventually_mem h)] with y hy ht
  rw [map_sum]
  exact w.piece_sum a α hy ht

theorem assemble [T2Space X] (hT : Carries T K) (hk : IsCompact K)
    (hv : K ⊆ v.region) (hs : ∀ i,v.S i ⊆ w.region)
    (β : w.I → P.BaseForm ⊤) (hc : ∀ i,Carried (β i) (w.S i))
    (he : ∀ (a : P.Display) (z : H a.dim),z ∈ a.domain → a.e.symm z ∈ w.region →
      evaluate a.domain z (read a α) = ∑ i,evaluate a.domain z (read a (β i))) :
    ∑ i,localAction T (w.chart i) (read (w.chart i) (β i)) = v.applyTo T α := by
  simp_rw [fun i => v.split (w.chart i) hT hk hv (hc i) (w.compact i) (w.sub i)]
  unfold applyTo
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_sum]
  apply congrArg (localAction T (v.chart j))
  apply evaluate_ext
  intro z hz
  rw [map_sum]
  simp only [v.piece_at (v.chart j) _ j hz,← Finset.smul_sum]
  by_cases hy : (v.chart j).e.symm z ∈ v.S j
  · exact congrArg (v.f j _ • ·) (he _ _ hz (hs j hy)).symm
  rw [v.off j _ hy,zero_smul,zero_smul]

theorem refine_eq [T2Space X] (hT : Carries T K) (hk : IsCompact K)
    (hv : K ⊆ v.region) (hs : ∀ i,v.S i ⊆ w.region) (α : P.BaseForm ⊤) :
    w.applyTo T α = v.applyTo T α :=
  w.assemble v hT hk hv hs _ (w.carried α) (fun a _ => w.piece_sum a α)

theorem independent [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)
    (hT : Carries T K) (hk : IsCompact K) (hw : K ⊆ w.region) (hv : K ⊆ v.region)
    (α : P.BaseForm ⊤) : w.applyTo T α = v.applyTo T α := by
  obtain ⟨u,hu,he⟩ := exists_inside P b hk (isOpen_interior.inter isOpen_interior)
    (subset_inter hw hv)
  exact (w.refine_eq u hT hk hu (fun i => (he i).trans inter_subset_left) α).trans
    (v.refine_eq u hT hk hu (fun i => (he i).trans inter_subset_right) α).symm

end Weights

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing