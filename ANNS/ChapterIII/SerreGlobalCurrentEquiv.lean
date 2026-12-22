module

public import ANNS.ChapterIII.SerreSliceResidual

/-! # ANNS III.2.132. The continuous dual of global forms consists of compactly supported currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)
variable (R : P.CurrentForm ⊤ p q)
variable [SigmaCompactSpace X] (d : A.Pure n)

open Dolbeault

include B d in
theorem testRestriction_injective (k l : ℕ) : Injective (testRestriction D L k l) := by
  intro T T' he
  let u := T - T'
  obtain ⟨m,hm⟩ := dual_carrier D L u
  obtain ⟨S,hS⟩ := slices_on B d (L.isCompact m)
  have hu : testRestriction D L k l u = 0 := by rw [show u = T-T' from rfl,map_sub,he,sub_self]
  have e (v : D.Global k l) : u v = 0 := by
    have ha := hm _ (S.residual_vanish D L hS v)
    have hb : u (D.into k l L (S.collect D L k l v)) = 0 :=
      DFunLike.congr_fun hu (S.collect D L k l v)
    rw [map_sub,hb,sub_zero] at ha
    exact ha
  exact sub_eq_zero.mp (ContinuousLinearMap.ext e)

omit [SigmaCompactSpace X] in
theorem slices_lift (S : Slices B) {U : Set X} (h : ∀ x ∈ U, S.total x = 1)
    (K : Compacts X) (hi : (K : Set X) ⊆ interior U)
    (hr : P.restrictCurrent p q (show Cover.outside K ≤ ⊤ from le_top) R = 0)
    {v : D.LF k l L} (ha : v ∈ carried D L k l a.base) :
    S.pair D L k l R (D.into k l L v) = displayPair B D L a R k l v := by
  rw [S.pair_local D L R a ha]
  symm
  rw [← sub_eq_zero,← map_sub]
  exact displayPair_zero_of_restrict B D L a R hr (S.residual_display D L a ha)
    (S.residual_outside D L h K hi v)

variable (hp : p+k = n) (hq : q+l = n)

theorem toCompactCurrent_injective : Injective (toCompactCurrent B D L d hp hq) := by
  intro T T' he
  apply testRestriction_injective B D L d k l
  apply (toBundleCurrent_bijective B D L d hp hq).1
  exact congrArg Subtype.val he

theorem toCompactCurrent_surjective : Surjective (toCompactCurrent B D L d hp hq) := by
  intro S
  obtain ⟨K,hK⟩ := (compactK_iff d S.val).mp S.property
  obtain ⟨m,hm⟩ := L.exists_superset_of_isCompact K.isCompact
  have hi : (K : Set X) ⊆ interior (L (m+1)) := hm.trans (L.subset_interior_succ m)
  obtain ⟨F,hF⟩ := slices_on B d (L.isCompact (m+1))
  refine ⟨F.pair D L k l S.val,Subtype.ext ?_⟩
  apply (toBundleCurrent_eq_iff B D L d hp hq
    (testRestriction D L k l (F.pair D L k l S.val)) S.val).mpr
  intro c i η t
  exact (slices_lift B D L c S.val F hF K hi hK (v := partnerInsert B D L c k l i η)
    (insertion_mem_carried D L (partnerChart B c) k l i η)).trans
      (displayPair_insert B D L c S.val i t)

theorem toCompactCurrent_bijective : Bijective (toCompactCurrent B D L d hp hq) :=
  ⟨toCompactCurrent_injective B D L d hp hq,toCompactCurrent_surjective B D L d hp hq⟩

def globalCurrentEquiv : StrongDual ℂ (D.Global k l) ≃ₗ[ℂ] compactK P d p q :=
  LinearEquiv.ofBijective (toCompactCurrent B D L d hp hq) (toCompactCurrent_bijective B D L d hp hq)

end ANNS.ChapterIII.SupportDuality
