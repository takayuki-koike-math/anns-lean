module

public import ANNS.ChapterIII.SerreLFCurrentEquiv

/-! # ANNS III.2.132. A finite partition recovers global jets on a prescribed compactum -/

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

theorem residual_vanish {K : Set X} (h : ∀ x ∈ K, S.total x = 1) (v : D.Global k l) :
    VanishesOn (D.readForm k l (v - D.into k l L (S.collect D L k l v))) K := by
  intro b x hx he i
  let e : D.Global k l →ₗ[ℂ] Alg b.dim := {
    toFun w := Form.point (D.readForm k l w) b x i
    map_add' u w := by rw [map_add,Form.point_add]
    map_smul' z w := by rw [map_smul,Form.point_smul,RingHom.id_apply] }
  change e (v - _) = 0
  rw [map_sub,sub_eq_zero]
  symm
  exact (S.collect_point D L v b hx i).trans (by rw [h x he,one_smul]; rfl)

theorem residual_outside {U : Set X} (h : ∀ x ∈ U, S.total x = 1) (K : Compacts X)
    (hi : (K : Set X) ⊆ interior U) (v : D.LF k l L) :
    v - S.collect D L k l (D.into k l L v) ∈ carried D L k l (Cover.outside K) := by
  let w := v - S.collect D L k l (D.into k l L v)
  obtain ⟨M,hm⟩ := w.property
  let N : Compacts X :=
    ⟨(M : Set X) ∩ (interior U)ᶜ,M.isCompact.inter_right isOpen_interior.isClosed_compl⟩
  refine ⟨N,fun _ hx hk => hx.2 (hi hk),(D.fixed_iff k l N _).mpr ?_⟩
  intro b x hx hn i
  by_cases e : x ∈ (M : Set X)
  · have hx' : x ∈ interior U := Classical.byContradiction fun g => hn ⟨e,g⟩
    rw [map_sub]
    exact S.residual_vanish D L h (D.into k l L v) b x hx (interior_subset hx') i
  exact (D.fixed_iff k l M _).mp hm b x hx e i

theorem residual_display (a : P.Display) {v : D.LF k l L}
    (ha : v ∈ carried D L k l a.base) :
    v - S.collect D L k l (D.into k l L v) ∈ carried D L k l a.base := by
  apply Submodule.sub_mem _ ha
  rw [S.collect_eq]
  exact Submodule.sum_mem _ fun i _ =>
    slice_preserves D L (partnerChart B (S.chart i)) (S.weight i) ha

end Slices

end ANNS.ChapterIII.SupportDuality
