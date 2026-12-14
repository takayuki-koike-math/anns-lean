module

public import ANNS.Foundations
public import ANNS.ChapterI.SmoothFunctionLimits

/-! # Completeness of C∞(U), ANNS I.6.41

The full jet embeds the actual function space into a countable product of
Banach spaces. Local uniform limits glue on overlapping compact sets and
are proved to be genuine jets. Hence the image is closed and the original
additive uniformity is complete.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} (hU : IsOpen U) (K : CompactCover U)

/-- Each point has a neighborhood contained in one of the compact sets. -/
def CompactCover.CoversLocally (K : CompactCover U) : Prop :=
  ∀ x ∈ U, ∃ j, K.sets j ∈ 𝓝 x

omit [NormedSpace ℝ E] in
/-- The nested-interior condition stated in ANNS supplies the local cover condition. -/
theorem CompactCover.coversLocally_of_nested
    (hK : ∀ j, K.sets j ⊆ interior (K.sets (j + 1))) : K.CoversLocally := by
  intro x hx
  obtain ⟨j, hj⟩ := K.covers x hx
  exact ⟨j + 1, mem_interior_iff_mem_nhds.mp (hK j hj)⟩

omit [NormedSpace ℝ E] in
/-- The source's nested-interior exhaustion is monotone. -/
theorem CompactCover.monotone_of_nested
    (hK : ∀ j, K.sets j ⊆ interior (K.sets (j + 1))) : Monotone K.sets :=
  monotone_nat_of_le_succ (fun j ↦ (hK j).trans interior_subset)

abbrev JetSpace := ∀ i : ℕ × ℕ, C(K.sets i.1, E [×i.2]→L[ℝ] ℂ)

/-- All compact jets, with their actual continuous-map values. -/
def fullJet : Space hU K →ₗ[ℂ] JetSpace K :=
  LinearMap.pi (fun i ↦ jetLinearMap hU K i.1 i.2)

theorem fullJet_injective : Injective (fullJet hU K) := by
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot.mpr
  intro f g h
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨i, hi⟩ := seminorms_separate hU K (f - g) hn
  apply hi
  change ‖jetLinearMap hU K i.1 i.2 (f - g)‖ = 0
  have hz : fullJet hU K (f - g) = 0 := by rw [map_sub, h, sub_self]
  have hi := congrFun hz i
  change jetLinearMap hU K i.1 i.2 (f - g) = 0 at hi
  rw [hi]
  exact map_zero (normSeminorm ℂ C(K.sets i.1, E [×i.2]→L[ℝ] ℂ))

def jetSpaceSeminorm (i : ℕ × ℕ) : Seminorm ℂ (JetSpace K) :=
  (normSeminorm ℂ C(K.sets i.1, E [×i.2]→L[ℝ] ℂ)).comp
    (LinearMap.proj (R := ℂ) (φ := fun i : ℕ × ℕ ↦ C(K.sets i.1, E [×i.2]→L[ℝ] ℂ)) i)

theorem jetSpace_withSeminorms : WithSeminorms (𝕜 := ℂ) (E := JetSpace K)
    (jetSpaceSeminorm K) := by
  exact (withSeminorms_pi (fun i : ℕ × ℕ ↦
    norm_withSeminorms ℂ C(K.sets i.1, E [×i.2]→L[ℝ] ℂ))).congr_equiv
      (Equiv.sigmaUnique (ℕ × ℕ) (fun _ ↦ Unit)).symm

theorem fullJet_isInducing : IsInducing (fullJet hU K) := by
  constructor
  have H := (fullJet hU K).withSeminorms_induced (jetSpace_withSeminorms K)
  have heq : SeminormFamily.comp (jetSpaceSeminorm K) (fullJet hU K) = seminorm hU K := rfl
  rw [heq] at H
  obtain ⟨h⟩ := H
  exact (withSeminorms hU K).topology_eq_withSeminorms.trans h.symm

instance : UniformSpace (Space hU K) := IsTopologicalAddGroup.rightUniformSpace (Space hU K)
instance : IsUniformAddGroup (Space hU K) := isUniformAddGroup_of_addCommGroup

theorem fullJet_isUniformInducing : IsUniformInducing (fullJet hU K) := by
  let : ∀ i : ℕ × ℕ, IsUniformAddGroup C(K.sets i.1, E [×i.2]→L[ℝ] ℂ) :=
    fun i ↦ @SeminormedAddCommGroup.to_isUniformAddGroup
      C(K.sets i.1, E [×i.2]→L[ℝ] ℂ) inferInstance
  exact AddMonoidHom.isUniformInducing_of_isInducing (fullJet_isInducing hU K)

/-- The all-orders limit of a convergent sequence of full jets is again an actual full jet. -/
theorem fullJet_range_closed (hK : K.CoversLocally) : IsClosed (range (fullJet hU K)) := by
  classical
  apply IsSeqClosed.isClosed
  intro z g hz hzg
  choose f hf using hz
  have hzf : z = fun a ↦ fullJet hU K (f a) := funext (fun a ↦ (hf a).symm)
  rw [hzf] at hzg
  have hlim (j m : ℕ) : Tendsto (fun a ↦ jetLinearMap hU K j m (f a)) atTop
      (𝓝 (g (j, m))) := by
    exact (continuous_apply (j, m)).tendsto g |>.comp hzg
  have hpoint (j m : ℕ) (x : K.sets j) :
      Tendsto (fun a ↦ iteratedFDerivWithin ℝ m (f a).val U x.val) atTop
        (𝓝 (g (j, m) x)) :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp (hlim j m)).tendsto_at x
  let G : E → FormalMultilinearSeries ℝ E ℂ := fun x m ↦
    if hx : x ∈ U then g ((K.covers x hx).choose, m)
      ⟨x, (K.covers x hx).choose_spec⟩ else 0
  have hG (j m : ℕ) (x : E) (hx : x ∈ K.sets j) : G x m = g (j, m) ⟨x, hx⟩ := by
    dsimp [G]
    rw [dite_eq_left (K.subset j hx)]
    exact tendsto_nhds_unique (hpoint _ m _) (hpoint j m ⟨x, hx⟩)
  have hlocal (m : ℕ) : TendstoLocallyUniformlyOn
      (fun a x ↦ iteratedFDerivWithin ℝ m (f a).val U x) (fun x ↦ G x m) atTop U := by
    intro v hv x hx
    obtain ⟨j, hj⟩ := hK x hx
    refine ⟨K.sets j, mem_nhdsWithin_of_mem_nhds hj, ?_⟩
    have h := ContinuousMap.tendsto_iff_tendstoUniformly.mp (hlim j m) v hv
    filter_upwards [h] with a ha y hy
    rw [hG j m y hy]
    exact ha ⟨y, hy⟩
  obtain ⟨hsmooth, hderiv⟩ := smooth_of_locallyUniform_jet hU (fun a ↦ (f a).property.1) hlocal
  let F : Functions U := ⟨fun x ↦ (G x 0).curry0, hsmooth, by
    intro x hx
    simp [G, hx]⟩
  refine ⟨F, ?_⟩
  funext i
  apply ContinuousMap.ext
  intro x
  exact (hderiv i.2 x.val (K.subset i.1 x.property)).symm.trans (hG i.1 i.2 x.val x.property)

/-- I.6.41: completeness for the canonical additive uniformity of C∞(U). -/
theorem completeSpace (hK : K.CoversLocally) : CompleteSpace (Space hU K) :=
  (fullJet_isUniformInducing hU K).completeSpace (fullJet_range_closed hU K hK).isComplete

end ANNS.SmoothFunctions
