module

public import ANNS.ChapterIII.SerreFiniteSlices

/-! # ANNS III.2.132. Finite partition formulas agree on common compact supports -/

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

namespace Slices

variable (S : Slices B) [T2Space X] (D : Cover Q) (L : CompactExhaustion X)
    (R : P.CurrentForm ⊤ p q)

theorem pair_eq (v : D.Global k l) :
    S.pair D L k l R v = ∑ i, displayPair B D L (S.chart i) R k l (S.piece D L k l i v) := by
  rw [pair,sum_apply]
  rfl

theorem collect_fixed {K : Compacts X} (hK : ∀ x ∈ (K : Set X), S.total x = 1)
    {v : D.LF k l L} (h : D.into k l L v ∈ D.fixed k l K) :
    S.collect D L k l (D.into k l L v) = v := by
  apply atLF_ext D L
  intro b x hx j
  rw [S.collect_point D L _ b hx]
  change S.total x • atLF D L k l b x j v = atLF D L k l b x j v
  by_cases he : x ∈ (K : Set X)
  · rw [hK x he,one_smul]
  have hw : atLF D L k l b x j v = 0 := (D.fixed_iff k l K _).mp h b x hx he j
  rw [hw,smul_zero]

theorem pair_local (a : P.Display) {v : D.LF k l L} (ha : v ∈ carried D L k l a.base) :
    S.pair D L k l R (D.into k l L v) =
      displayPair B D L a R k l (S.collect D L k l (D.into k l L v)) := by
  rw [S.pair_eq,S.collect_eq,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    cutFunctional_local B D L (S.chart i) a R (S.weight i) ha

theorem pair_display (a : P.Display) {K : Compacts X} (hK : ∀ x ∈ (K : Set X), S.total x = 1)
    {v : D.LF k l L} (h : D.into k l L v ∈ D.fixed k l K)
    (ha : v ∈ carried D L k l a.base) :
    S.pair D L k l R (D.into k l L v) = displayPair B D L a R k l v := by
  rw [S.pair_local D L R a ha,S.collect_fixed D L hK h]

theorem pair_agree (T : Slices B) {K M : Compacts X}
    (hK : ∀ x ∈ (K : Set X), S.total x = 1) (hM : ∀ x ∈ (M : Set X), T.total x = 1)
    {v : D.LF k l L} (h : D.into k l L v ∈ D.fixed k l K)
    (e : D.into k l L v ∈ D.fixed k l M) :
    S.pair D L k l R (D.into k l L v) = T.pair D L k l R (D.into k l L v) := by
  have E := S.collect_fixed D L hK h
  rw [S.collect_eq] at E
  rw [S.pair_eq]
  symm
  calc
    _ = T.pair D L k l R (D.into k l L (∑ i, S.piece D L k l i (D.into k l L v))) :=
      congrArg (fun u => T.pair D L k l R (D.into k l L u)) E.symm
    _ = _ := by
      rw [map_sum,map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        T.pair_display D L R (S.chart i) hM (S.piece_fixed D L i M e)
          (S.piece_carried D L i _)

end Slices

end ANNS.ChapterIII.SupportDuality
