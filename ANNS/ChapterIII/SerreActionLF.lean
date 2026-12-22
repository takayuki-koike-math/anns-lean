module

public import ANNS.ChapterIII.SerreSliceAgreement

/-! # ANNS III.2.132. Gluing the local actions as a continuous functional on LF tests -/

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

def partitionFor (K : Compacts X) : Slices B :=
  (slices_on B d K.isCompact).choose

theorem partition_total (K : Compacts X) : ∀ x ∈ (K : Set X), (partitionFor B d K).total x = 1 :=
  (slices_on B d K.isCompact).choose_spec

def currentValue (v : D.LF k l L) : ℂ :=
  (partitionFor B d v.property.choose).pair D L k l R (D.into k l L v)

theorem currentValue_eq (S : Slices B) {K : Compacts X} (hK : ∀ x ∈ (K : Set X), S.total x = 1)
    {v : D.LF k l L} (hv : D.into k l L v ∈ D.fixed k l K) :
    currentValue B D L R d v = S.pair D L k l R (D.into k l L v) :=
  Slices.pair_agree _ D L R S (partition_total B d v.property.choose) hK
    (v := v) v.property.choose_spec hv

theorem currentValue_on (K : Compacts X) {v : D.LF k l L}
    (hv : D.into k l L v ∈ D.fixed k l K) :
    currentValue B D L R d v = (partitionFor B d K).pair D L k l R (D.into k l L v) :=
  currentValue_eq B D L R d _ (partition_total B d K) hv

def currentLinear (k l : ℕ) : D.LF k l L →ₗ[ℂ] ℂ where
  toFun := currentValue B D L R d
  map_add' v w := by
    obtain ⟨K,hK⟩ := v.property
    obtain ⟨M,hM⟩ := w.property
    have h : D.into k l L v ∈ D.fixed k l (K ⊔ M) := D.fixed_mono k l K _ subset_union_left hK
    have e : D.into k l L w ∈ D.fixed k l (K ⊔ M) := D.fixed_mono k l M _ subset_union_right hM
    have t : D.into k l L (v+w) ∈ D.fixed k l (K ⊔ M) := by
      rw [map_add]
      exact Submodule.add_mem _ h e
    rw [currentValue_on B D L R d _ t,currentValue_on B D L R d _ h,
      currentValue_on B D L R d _ e,map_add,map_add]
  map_smul' z v := by
    obtain ⟨K,hK⟩ := v.property
    have h : D.into k l L v ∈ D.fixed k l K := hK
    have e : D.into k l L (z • v) ∈ D.fixed k l K := by
      rw [map_smul]
      exact Submodule.smul_mem _ _ h
    rw [currentValue_on B D L R d _ e,currentValue_on B D L R d _ h,map_smul,map_smul,
      RingHom.id_apply]

def currentOnLF (k l : ℕ) : StrongDual ℂ (D.LF k l L) where
  toLinearMap := currentLinear B D L R d k l
  cont := by
    apply (D.lf_continuous_iff k l L _).mpr
    intro j
    let T := (partitionFor B d (Cover.stageSet L j)).pair D L k l R
    refine Continuous.congr (T.continuous.comp
      ((D.into k l L).continuous.comp (D.insertStage k l L j).continuous)) ?_
    intro v
    exact (currentValue_on B D L R d (Cover.stageSet L j)
      (v := D.insertStage k l L j v) v.property).symm

theorem currentOnLF_local {v : D.LF k l L} (ha : v ∈ carried D L k l a.base) :
    currentOnLF B D L R d k l v = displayPair B D L a R k l v :=
  Slices.pair_display _ D L R a (partition_total B d v.property.choose) v.property.choose_spec ha

end ANNS.ChapterIII.SupportDuality
