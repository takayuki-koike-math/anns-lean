module

public import ANNS.ChapterI.TestFunctionNotFrechet

/-! # Continuous restriction of actual smooth functions, toward ANNS I.8.14

Restriction uses the established zero-extension convention for functions on open
sets. Every target compact derivative seminorm is bounded by one source seminorm.
This also proves independence from the chosen monotone compact exhaustion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)

def restrictionLM : Functions U →ₗ[ℂ] Functions V where
  toFun f := ⟨V.indicator f.val,
    (f.property.1.mono hVU).congr (fun x hx ↦ indicator_of_mem hx _),
    fun x hx ↦ indicator_of_notMem hx _⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ V <;> simp [hx]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ V <;> simp [hx]

theorem restrictionLM_eqOn (f : Functions U) : EqOn (restrictionLM hVU f).val f.val V :=
  fun _ hx ↦ indicator_of_mem hx _

include hV in
theorem restriction_jets (hU : IsOpen U) (f : Functions U) (m : ℕ)
    {x : E} (hx : x ∈ V) :
    iteratedFDerivWithin ℝ m (restrictionLM hVU f).val V x=
      iteratedFDerivWithin ℝ m f.val U x := by
  have hd : ContDiffAt ℝ m f.val x :=
    (f.property.1.contDiffAt (hU.mem_nhds (hVU hx))).of_le (by simp)
  have hd' : ContDiffAt ℝ m (restrictionLM hVU f).val x :=
    ((restrictionLM hVU f).property.1.contDiffAt (hV.mem_nhds hx)).of_le (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn hd' hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hd (hVU hx)]
  have he : (restrictionLM hVU f).val =ᶠ[𝓝 x] f.val := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact restrictionLM_eqOn hVU f hy
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds

theorem seminorm_restriction_le (hU : IsOpen U) (K : CompactCover U) (L : CompactCover V)
    (j k m : ℕ) (hLK : L.sets j ⊆ K.sets k) (f : Functions U) :
    seminorm hV L (j,m) (restrictionLM hVU f) ≤ seminorm hU K (k,m) f := by
  apply (ContinuousMap.norm_le _ (apply_nonneg _ f)).mpr
  intro x
  change ‖iteratedFDerivWithin ℝ m (restrictionLM hVU f).val V x.val‖ ≤ _
  rw [restriction_jets hV hVU hU f m (L.subset j x.property)]
  exact norm_jet_le_seminorm hU K k m f (hLK x.property)

def restriction (hU : IsOpen U) (K : CompactCover U) (L : CompactCover V)
    (hK : K.CoversLocally) (hm : Monotone K.sets) : Space hU K →L[ℂ] Space hV L where
  toLinearMap := restrictionLM hVU
  cont := (withSeminorms hV L).continuous_of_continuous_comp
    (E := Space hU K) (show Space hU K →ₗ[ℂ] Space hV L from restrictionLM hVU) (by
    rintro ⟨j,m⟩
    obtain ⟨k,hk⟩ := K.compact_subset_stage hK hm (L.compact j) ((L.subset j).trans hVU)
    exact Seminorm.continuous_of_le ((withSeminorms hU K).continuous_seminorm (k,m))
      (seminorm_restriction_le hV hVU hU K L j k m hk))

/-- The smooth-function topology is independent of its monotone compact exhaustion. -/
def changeCompactCover (hU : IsOpen U) (K L : CompactCover U)
    (hK : K.CoversLocally) (hmK : Monotone K.sets)
    (hL : L.CoversLocally) (hmL : Monotone L.sets) :
    Space hU K ≃L[ℂ] Space hU L where
  toFun := restriction hU Subset.rfl hU K L hK hmK
  invFun := restriction hU Subset.rfl hU L K hL hmL
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · change U.indicator (U.indicator f.val) x=f.val x
      simp only [indicator_of_mem hx]
    · change U.indicator (U.indicator f.val) x=f.val x
      rw [indicator_of_notMem hx,f.property.2 x hx]
  right_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · change U.indicator (U.indicator f.val) x=f.val x
      simp only [indicator_of_mem hx]
    · change U.indicator (U.indicator f.val) x=f.val x
      rw [indicator_of_notMem hx,f.property.2 x hx]
  continuous_toFun := (restriction hU Subset.rfl hU K L hK hmK).continuous
  continuous_invFun := (restriction hU Subset.rfl hU L K hL hmL).continuous

end ANNS.SmoothFunctions
