module

public import ANNS.ChapterI.NativeOpenPrimalForms

/-! # I.8.53: gluing actual local bundle-valued forms

Restriction to two opens is injective and its image is exactly the kernel
of the difference on their intersection. Smoothness is checked locally in
the genuine bundle charts. The bundle need not be trivial or flat.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

theorem smoothOn_union (U V : Opens M) (α : Section (E := E) (B := B) p)
    (hU : SmoothOn A U α) (hV : SmoothOn A V α) : SmoothOn A (U ⊔ V) α := by
  intro j y hy
  rcases hy.2 with hx | hx
  · exact ((hU j).contDiffAt ((domain A U j).isOpen.mem_nhds ⟨hy.1,hx⟩)).contDiffWithinAt
  · exact ((hV j).contDiffAt ((domain A V j).isOpen.mem_nhds ⟨hy.1,hx⟩)).contDiffWithinAt

def glue (U V : Opens M) (α : Space A U p) (β : Space A V p)
    (h : ∀ x ∈ U ⊓ V,α.val x=β.val x) : Space A (U ⊔ V) p := by
  classical
  let s : Section (E := E) (B := B) p := fun x ↦ if x ∈ U then α.val x else β.val x
  have hU : ∀ x ∈ U,s x=α.val x := fun _ hx ↦ ite_eq_left hx
  have hV : ∀ x ∈ V,s x=β.val x := by
    intro x hx
    dsimp [s]
    split_ifs with hxU
    · exact h x ⟨hxU,hx⟩
    · rfl
  exact pack A (U ⊔ V) s (smoothOn_union A U V s
    (smoothOn_congr A α.property.1 hU) (smoothOn_congr A β.property.1 hV))

theorem glue_left (U V : Opens M) (α : Space A U p) (β : Space A V p)
    (h : ∀ x ∈ U ⊓ V,α.val x=β.val x) {x : M} (hx : x ∈ U) :
    (glue A U V α β h).val x=α.val x := by
  classical
  dsimp only [glue]
  rw [pack_apply A (U ⊔ V) _ _ (Or.inl hx),ite_eq_left hx]

theorem glue_right (U V : Opens M) (α : Space A U p) (β : Space A V p)
    (h : ∀ x ∈ U ⊓ V,α.val x=β.val x) {x : M} (hx : x ∈ V) :
    (glue A U V α β h).val x=β.val x := by
  classical
  dsimp only [glue]
  rw [pack_apply A (U ⊔ V) _ _ (Or.inr hx)]
  split_ifs with hxU
  · exact h x ⟨hxU,hx⟩
  · rfl

def diagonal (U V : Opens M) (p : ℕ) : Space A (U ⊔ V) p →ₗ[ℂ]
    Space A U p × Space A V p :=
  (restriction A U (U ⊔ V) le_sup_left).prod (restriction A V (U ⊔ V) le_sup_right)

def difference (U V : Opens M) (p : ℕ) : (Space A U p × Space A V p) →ₗ[ℂ]
    Space A (U ⊓ V) p :=
  (restriction A (U ⊓ V) U inf_le_left).comp (LinearMap.fst ℂ _ _)-
    (restriction A (U ⊓ V) V inf_le_right).comp (LinearMap.snd ℂ _ _)

theorem difference_apply (U V : Opens M) (z : Space A U p × Space A V p)
    {x : M} (hx : x ∈ U ⊓ V) : (difference A U V p z).val x=z.1.val x-z.2.val x := by
  change (restriction A (U ⊓ V) U inf_le_left z.1).val x-
    (restriction A (U ⊓ V) V inf_le_right z.2).val x=_
  rw [restriction_apply A (U ⊓ V) U inf_le_left z.1 hx,
    restriction_apply A (U ⊓ V) V inf_le_right z.2 hx]

theorem diagonal_injective (U V : Opens M) (p : ℕ) : Injective (diagonal A U V p) := by
  intro α β h
  apply ext A
  intro x hx
  rcases hx with hx | hx
  · have H := congrArg (fun z : Space A U p × Space A V p ↦ z.1.val x) h
    change (restriction A U (U ⊔ V) le_sup_left α).val x=
      (restriction A U (U ⊔ V) le_sup_left β).val x at H
    rwa [restriction_apply A U (U ⊔ V) le_sup_left α hx,
      restriction_apply A U (U ⊔ V) le_sup_left β hx] at H
  · have H := congrArg (fun z : Space A U p × Space A V p ↦ z.2.val x) h
    change (restriction A V (U ⊔ V) le_sup_right α).val x=
      (restriction A V (U ⊔ V) le_sup_right β).val x at H
    rwa [restriction_apply A V (U ⊔ V) le_sup_right α hx,
      restriction_apply A V (U ⊔ V) le_sup_right β hx] at H

theorem difference_diagonal (U V : Opens M) (α : Space A (U ⊔ V) p) :
    difference A U V p (diagonal A U V p α)=0 := by
  apply ext A
  intro x hx
  rw [difference_apply A U V _ hx]
  change (restriction A U (U ⊔ V) le_sup_left α).val x-
    (restriction A V (U ⊔ V) le_sup_right α).val x=0
  rw [restriction_apply A U (U ⊔ V) le_sup_left α hx.1,
    restriction_apply A V (U ⊔ V) le_sup_right α hx.2,sub_self]

theorem range_diagonal (U V : Opens M) (p : ℕ) :
    (diagonal A U V p).range=(difference A U V p).ker := by
  apply le_antisymm
  · rintro _ ⟨α,rfl⟩
    exact difference_diagonal A U V α
  · intro z hz
    have h : ∀ x ∈ U ⊓ V,z.1.val x=z.2.val x := by
      intro x hx
      have H := congrArg (fun f : Space A (U ⊓ V) p ↦ f.val x) hz
      rw [difference_apply A U V z hx] at H
      exact sub_eq_zero.mp H
    refine ⟨glue A U V z.1 z.2 h,?_⟩
    apply Prod.ext
    · apply ext A
      intro x hx
      change (restriction A U (U ⊔ V) le_sup_left _).val x=z.1.val x
      rw [restriction_apply A U (U ⊔ V) le_sup_left _ hx,glue_left A U V _ _ h hx]
    · apply ext A
      intro x hx
      change (restriction A V (U ⊔ V) le_sup_right _).val x=z.2.val x
      rw [restriction_apply A V (U ⊔ V) le_sup_right _ hx,glue_right A U V _ _ h hx]

end ANNS.BundleConnection.Primal.Open
