module

public import ANNS.ChapterIII.SerreCutFunctional

/-! # ANNS III.2.132. Finite families of cutoffs subordinate to partner displays -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {B : Partners P Q} {p q k l n : ℕ}

/-- The display on the current side selects the partner frame on the test side. -/
structure Slices (B : Partners P Q) where
  ι : Type
  [fin : Fintype ι]
  chart : ι → P.Display
  weight : ∀ i, Cut (partnerChart B (chart i))

attribute [instance] Slices.fin

namespace Slices

variable (S : Slices B)

def total (x : X) : ℂ := ∑ i, ((S.weight i).val x : ℂ)

variable [T2Space X] (D : Cover Q) (L : CompactExhaustion X) (k l : ℕ)

def piece (i : S.ι) : D.Global k l →L[ℂ] D.LF k l L :=
  sliceTest D L (partnerChart B (S.chart i)) (S.weight i) k l

def collect : D.Global k l →L[ℂ] D.LF k l L := ∑ i, S.piece D L k l i

def pair (R : P.CurrentForm ⊤ p q) : StrongDual ℂ (D.Global k l) :=
  ∑ i, cutFunctional B D L (S.chart i) R (S.weight i) k l

variable {k l}

theorem collect_eq (v : D.Global k l) : S.collect D L k l v = ∑ i, S.piece D L k l i v := by
  rw [collect,sum_apply]

theorem piece_point (i : S.ι) (v : D.Global k l) (b : Q.Display) {x : X}
    (hx : x ∈ b.base) (j : Fin r) :
    atLF D L k l b x j (S.piece D L k l i v) =
      ((S.weight i).val x : ℂ) • Form.point (D.readForm k l v) b x j :=
  slice_point D L (partnerChart B (S.chart i)) (S.weight i) v b hx j

theorem piece_carried (i : S.ι) (v : D.Global k l) :
    S.piece D L k l i v ∈ carried D L k l (S.chart i).base :=
  slice_carried D L (partnerChart B (S.chart i)) (S.weight i) v

theorem piece_fixed (i : S.ι) (K : Compacts X) {v : D.Global k l} (h : v ∈ D.fixed k l K) :
    D.into k l L (S.piece D L k l i v) ∈ D.fixed k l K := by
  apply (D.fixed_iff k l K _).mpr
  intro b x hx hn j
  exact (S.piece_point D L i v b hx j).trans (by rw [(D.fixed_iff k l K _).mp h b x hx hn j,
    smul_zero])

theorem collect_point (v : D.Global k l) (b : Q.Display) {x : X} (hx : x ∈ b.base) (j : Fin r) :
    atLF D L k l b x j (S.collect D L k l v) =
      S.total x • Form.point (D.readForm k l v) b x j := by
  rw [S.collect_eq,map_sum,total,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => S.piece_point D L i v b hx j

end Slices

theorem slices_on (B : Partners P Q) [T2Space X] [SigmaCompactSpace X] (d : A.Pure n)
    {K : Set X} (hK : IsCompact K) : ∃ S : Slices B, ∀ x ∈ K, S.total x = 1 := by
  let := d.charted
  let := d.real ∞
  let U (a : P.Inside ⊤) := (a.val.base : Set X)
  obtain ⟨M⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) hK (U := U)
    (fun a => a.val.base.isOpen) (fun y _ => mem_iUnion.mpr (inside P
      (show y ∈ (⊤ : Opens X) from trivial)))
  let S : Slices B := {
    ι := M.Index
    chart i := (M.chart i).val
    weight i := ⟨M.weight i,smooth_weight Q d (M.weight i).contMDiff,M.compact i,M.subordinate i⟩ }
  refine ⟨S,fun x hx => ?_⟩
  change ∑ i, (M.weight i x : ℂ) = 1
  rw [← Complex.ofReal_sum,M.sum_eq_one x hx,Complex.ofReal_one]

end ANNS.ChapterIII.SupportDuality

