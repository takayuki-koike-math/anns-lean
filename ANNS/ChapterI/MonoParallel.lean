module

public import ANNS.ChapterI.MonoLoop

/-! # Conjugate monodromies give a fixed value in the change-of-frame bundle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open AlgebraicTopology
variable {X G ι κ : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G) (d : Cocycle κ X G) (hc : c.IsFlat) (hd : d.IsFlat)

theorem product_twist (j : ℕ → ι × κ) (z : ℕ → X) (n : ℕ) :
    (twisted c d hc hd).transportProduct j z n =
      twist (c.transportProduct (fun k ↦ (j k).1) z n)
        (d.transportProduct (fun k ↦ (j k).2) z n) := by
  induction n with
  | zero =>
    simp only [Cocycle.transportProduct]
    ext v
    change v = (1 : G) * v * 1⁻¹
    simp
  | succ n ih =>
    simp only [Cocycle.transportProduct,ih]
    exact twist_mul _ _ _ _

theorem monodromy_twist {x : X} (i : ι) (k : κ) (hi : x ∈ c.U i) (hk : x ∈ d.U k)
    (a : (Pi1 X x)ᵐᵒᵖ) :
    (twisted c d hc hd).flatMonodromy (F := G) (twisted_flat c d hc hd) (i,k) ⟨hi,hk⟩ a =
      twist (c.flatMonodromy (F := G) hc i hi a) (d.flatMonodromy (F := G) hd k hk a) := by
  obtain ⟨γ,rfl⟩ := loop_rep a
  obtain ⟨n,t,j,h₀,h₁,hj,hj',ht,hs⟩ := subdivide (twisted c d hc hd) (i,k) ⟨hi,hk⟩ γ
  rw [loop_product _ (twisted_flat c d hc hd) G _ _ γ n t j h₀ h₁ hj hj' ht hs,
    product_twist,
    loop_product c hc G i hi γ n t (fun l ↦ (j l).1) h₀ h₁ (congrArg Prod.fst hj)
      (congrArg Prod.fst hj') ht (fun l hl _ hu ↦ (hs l hl hu).1),
    loop_product d hd G k hk γ n t (fun l ↦ (j l).2) h₀ h₁ (congrArg Prod.snd hj)
      (congrArg Prod.snd hj') ht (fun l hl _ hu ↦ (hs l hl hu).2)]

def Conjugate {x : X} (ρ σ : Rep x G) : Prop :=
  ∃ g : G, ∀ a, σ a = g * ρ a * g⁻¹

theorem parallel_change [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {x : X} (i : ι) (k : κ) (hi : x ∈ c.U i) (hk : x ∈ d.U k) (g : G)
    (hg : ∀ a, d.flatMonodromy (F := G) hd k hk a =
      g * c.flatMonodromy (F := G) hc i hi a * g⁻¹) :
    ∃ w : (twisted c d hc hd).ParallelValues G, w.val (i,k) x = g := by
  apply (twisted c d hc hd).parallelValues_of_fixed (twisted_flat c d hc hd) _ ⟨hi,hk⟩
  intro a
  rw [monodromy_twist c d hc hd i k hi hk,hg]
  change (g * c.flatMonodromy (F := G) hc i hi a * g⁻¹) * g *
    (c.flatMonodromy (F := G) hc i hi a)⁻¹ = g
  group

def LocallyConstant {α : Type*} (D : Change c d α) : Prop :=
  ∀ a, IsLocallyConstant (fun y : D.W a ↦ D.ψ a y)

def toGauge (w : (twisted c d hc hd).ParallelValues G) : Change c d (ι × κ) where
  W := joint c d
  opened := (twisted c d hc hd).isOpen_U
  cover := (twisted c d hc hd).cover
  l := Prod.fst
  r := Prod.snd
  left _ := inter_subset_left
  right _ := inter_subset_right
  ψ := w.val
  cont a := continuousOn_iff_continuous_domRestrict.mpr (w.locally a).continuous

theorem toGauge_compatible (w : (twisted c d hc hd).ParallelValues G) :
    (toGauge c d hc hd w).Compatible := by
  rw [Change.compatible_iff]
  intro a b y ha hb
  have h := w.change a b y ha hb
  change w.val a y = d.transition a.2 b.2 y * w.val b y * (c.transition a.1 b.1 y)⁻¹ at h
  exact mul_eq_of_eq_mul_inv h

theorem gauge_of_conjugate [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {x : X} (i : ι) (k : κ) (hi : x ∈ c.U i) (hk : x ∈ d.U k)
    (h : Conjugate (c.flatMonodromy (F := G) hc i hi) (d.flatMonodromy (F := G) hd k hk)) :
    ∃ D : Change c d X, D.Compatible ∧ LocallyConstant c d D := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨w,_⟩ := parallel_change c d hc hd i k hi hk g hg
  let D := toGauge c d hc hd w
  exact ⟨D.pointCover,D.compatible_pointCover (toGauge_compatible c d hc hd w),
    fun a ↦ w.locally (D.cover a).choose⟩

end ANNS.CousinData.Flat
