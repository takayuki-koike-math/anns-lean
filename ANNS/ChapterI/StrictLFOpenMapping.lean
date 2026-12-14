module

public import ANNS.ChapterI.FrechetOpenMapping

/-! # ANNS I.6.46: open mapping for strict LF spaces

On each target stage, I.6.47 and Baire's theorem find a single source
stage whose intersection with the stage preimage maps onto it. The
Frechet open mapping theorem and the final-topology neighborhood criterion
then give openness in the LF topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped Pointwise

namespace ANNS.StrictLF

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
variable [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
variable [IsUniformAddGroup F] [ContinuousSMul ℝ F] [T2Space F]

/-- The closed part of one source stage mapping into a specified target stage. -/
def preStage (f : E →L[ℝ] F) (S : Submodule ℝ E) (T : Submodule ℝ F) : Submodule ℝ S :=
  T.comap (f.toLinearMap.comp S.subtype)

def stageMap (f : E →L[ℝ] F) (S : Submodule ℝ E) (T : Submodule ℝ F) :
    preStage f S T →L[ℝ] T :=
  ((f.comp S.subtypeL).comp (preStage f S T).subtypeL).codRestrict T (fun x ↦ x.property)

omit [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [IsUniformAddGroup F] [ContinuousSMul ℝ F] [T2Space F] in
theorem preStage_closed (f : E →L[ℝ] F) (S : Submodule ℝ E) (T : Submodule ℝ F)
    (hT : IsClosed (T : Set F)) : IsClosed (preStage f S T : Set S) :=
  hT.preimage (f.continuous.comp S.subtypeL.continuous)

/-- A single source stage suffices to map onto any fixed Frechet target stage. -/
theorem exists_surjective_stage (f : E →L[ℝ] F) (hf : Surjective f)
    (S : ℕ → Submodule ℝ E) [∀ n, CompleteSpace (S n)] [∀ n, FirstCountableTopology (S n)]
    (hcover : ∀ x : E, ∃ n, x ∈ S n)
    (T : Submodule ℝ F) (hT : IsClosed (T : Set F))
    [CompleteSpace T] [FirstCountableTopology T] :
    ∃ n, Surjective (stageMap f (S n) T) := by
  classical
  let : ∀ n, IsUniformAddGroup (S n) := fun n ↦ (S n).toAddSubgroup.isUniformAddGroup
  let : IsUniformAddGroup T := T.toAddSubgroup.isUniformAddGroup
  let : ∀ n, IsUniformAddGroup (preStage f (S n) T) :=
    fun n ↦ (preStage f (S n) T).toAddSubgroup.isUniformAddGroup
  let : ∀ n, CompleteSpace (preStage f (S n) T) :=
    fun n ↦ (preStage_closed f (S n) T hT).isComplete.completeSpace_coe
  let : ∀ n, FirstCountableTopology (preStage f (S n) T) := fun n ↦
    Topology.IsInducing.firstCountableTopology (f := (preStage f (S n) T).subtype) .subtypeVal
  let : (uniformity T).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have hcov : (⋃ n, Set.range (stageMap f (S n) T)) = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨x, hxy⟩ := hf y.val
    obtain ⟨n, hn⟩ := hcover x
    refine mem_iUnion.mpr ⟨n, ?_⟩
    let z : preStage f (S n) T := ⟨⟨x, hn⟩, by change f x ∈ T; rw [hxy]; exact y.property⟩
    exact ⟨z, Subtype.ext hxy⟩
  by_contra hn
  have hm : ∀ n, IsMeagre (Set.range (stageMap f (S n) T)) := fun n ↦
    (ANNS.FrechetOpen.meagre_or_surjective (stageMap f (S n) T)).resolve_right (fun h ↦ hn ⟨n, h⟩)
  have hall := isMeagre_iUnion hm
  rw [hcov] at hall
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hall

/-- The strict LF open mapping theorem, with the actual embedded stage topologies. -/
theorem isOpenMap_surjective (f : E →L[ℝ] F) (hf : Surjective f)
    (S : ℕ → Submodule ℝ E) [∀ n, CompleteSpace (S n)] [∀ n, FirstCountableTopology (S n)]
    (hScover : ∀ x : E, ∃ n, x ∈ S n)
    (T : ℕ → Submodule ℝ F) [∀ n, CompleteSpace (T n)] [∀ n, FirstCountableTopology (T n)]
    (hTclosed : ∀ n, IsClosed (T n : Set F))
    (hTcover : ∀ y : F, ∃ n, y ∈ T n) (hfinal : IsFinal T) : IsOpenMap f := by
  let : ∀ n, IsUniformAddGroup (S n) := fun n ↦ (S n).toAddSubgroup.isUniformAddGroup
  let : ∀ n, IsUniformAddGroup (T n) := fun n ↦ (T n).toAddSubgroup.isUniformAddGroup
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  intro A hA
  obtain ⟨V, hV, hVA⟩ := (nhds_hasBasis_absConvex ℝ E).mem_iff.mp hA
  have himage : f '' V ∈ 𝓝 (0 : F) := by
    apply hfinal.absConvex_mem_nhds hTcover
      ⟨hV.2.1.image f.toLinearMap, hV.2.2.linear_image f.toLinearMap⟩
    intro j
    obtain ⟨n, hn⟩ := exists_surjective_stage f hf S hScover (T j) (hTclosed j)
    let : CompleteSpace (preStage f (S n) (T j)) :=
      (preStage_closed f (S n) (T j) (hTclosed j)).isComplete.completeSpace_coe
    let : IsUniformAddGroup (preStage f (S n) (T j)) :=
      (preStage f (S n) (T j)).toAddSubgroup.isUniformAddGroup
    let : FirstCountableTopology (preStage f (S n) (T j)) :=
      Topology.IsInducing.firstCountableTopology (f := (preStage f (S n) (T j)).subtype) .subtypeVal
    let g : preStage f (S n) (T j) →L[ℝ] E :=
      (S n).subtypeL.comp (preStage f (S n) (T j)).subtypeL
    have hpre : g ⁻¹' V ∈ 𝓝 0 := g.continuous.tendsto 0 (by simpa only [map_zero] using hV.1)
    have ho := ANNS.FrechetOpen.isOpenMap_frechet (stageMap f (S n) (T j)) hn
    have him : stageMap f (S n) (T j) '' (g ⁻¹' V) ∈ 𝓝 0 := by
      simpa only [map_zero] using ho.image_mem_nhds hpre
    apply mem_of_superset him
    rintro y ⟨z, hz, rfl⟩
    exact ⟨g z, hz, rfl⟩
  exact mem_of_superset himage (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hVA hx)

end ANNS.StrictLF
