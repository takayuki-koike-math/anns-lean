module

public import ANNS.ChapterI.SmoothFunctionTopology

/-! # ANNS III.1, p.365. Compact supremum seminorms on any linear space of continuous functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000

namespace ANNS.ChapterIII.CompactOpen

open Topology TopologicalSpace Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] (S : Submodule ℂ C(X,ℂ)) (K : CompactExhaustion X)

local instance compacts (K : CompactExhaustion X) (j : ℕ) : CompactSpace (K j) :=
  isCompact_iff_compactSpace.mp (K.isCompact j)

def compactValues : ↥S →ₗ[ℂ] ∀ j, C(K j,ℂ) where
  toFun f j := ContinuousMap.restrict (K j) f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compactValues_tendsto {ι : Type*} {p : Filter ι} {F : ι → ↥S}
    {f : ↥S} :
    Tendsto F p (𝓝 f) ↔ Tendsto (compactValues S K ∘ F) p (𝓝 (compactValues S K f)) := by
  rw [tendsto_subtype_rng,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn,
    tendsto_pi_nhds]
  constructor
  · intro h j
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (h _ (K.isCompact j))
  · intro h S hS
    obtain ⟨j,hj⟩ := K.exists_superset_of_isCompact hS
    apply TendstoUniformlyOn.mono _ hj
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp (h j)

theorem compactValues_inducing : IsInducing (compactValues S K) := by
  rw [isInducing_iff_nhds]
  intro f
  apply le_antisymm
  · exact tendsto_iff_comap.mp ((compactValues_tendsto S K (F := id)).mp tendsto_id)
  · exact tendsto_id'.mp ((compactValues_tendsto S K (F := id)).mpr tendsto_comap)

def valueSup (j : ℕ) : Seminorm ℂ (∀ j, C(K j,ℂ)) :=
  (normSeminorm ℂ C(K j,ℂ)).comp
    (LinearMap.proj (R := ℂ) (φ := fun j : ℕ ↦ C(K j,ℂ)) j)

theorem valueSup_seminorms : WithSeminorms (𝕜 := ℂ) (E := ∀ j, C(K j,ℂ)) (valueSup K) :=
  (withSeminorms_pi (fun j : ℕ ↦ norm_withSeminorms ℂ C(K j,ℂ))).congr_equiv
    (Equiv.sigmaUnique ℕ (fun _ ↦ Unit)).symm

def supNorm (K : CompactExhaustion X) : SeminormFamily ℂ (↥S) ℕ :=
  SeminormFamily.comp (E := ↥S) (σ₁₂ := RingHom.id ℂ) (valueSup K) (compactValues S K)

theorem supNorm_eq (j : ℕ) (f : ↥S) :
    supNorm S K j f = ‖ContinuousMap.restrict (K j) f.val‖ := rfl

theorem supNorm_le_iff (j : ℕ) (f : ↥S) {C : ℝ} (h : 0 ≤ C) :
    supNorm S K j f ≤ C ↔ ∀ x ∈ K j, ‖f.val x‖ ≤ C := by
  rw [supNorm_eq,ContinuousMap.norm_le _ h]
  exact ⟨fun h x hx ↦ h ⟨x,hx⟩,fun h x ↦ h x.val x.property⟩

theorem induceFamily {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] (T : E →ₗ[ℂ] F)
    (p : SeminormFamily ℂ F ℕ) (h : WithSeminorms p) (he : IsInducing T) :
    WithSeminorms (p.comp T) := IsInducing.withSeminorms h he

theorem compact_seminorms : WithSeminorms (𝕜 := ℂ) (E := ↥S) (supNorm S K) := by
  unfold supNorm
  have he := induceFamily (E := ↥S) (F := ∀ j, C(K j,ℂ)) (compactValues S K)
    (valueSup K) (valueSup_seminorms K) (compactValues_inducing S K)
  exact he

end ANNS.ChapterIII.CompactOpen
