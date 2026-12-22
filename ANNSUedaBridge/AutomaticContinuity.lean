module

public import ANNS.ChapterI.FrechetOpenMapping
public import Mathlib.Tactic

/-! # ANNS IV.2.27. Automatic continuity for a kernel presented by countably many Fréchet spaces. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A linear parametrization by a complete first countable locally convex space.
The image is not assumed closed. -/
inductive Presented (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    Set E → Prop
  | image {G : Type} [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
      [ContinuousSMul ℂ G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [CompleteSpace G] [FirstCountableTopology G]
      (g : G →L[ℂ] E) : Presented E (Set.range g)

variable [ContinuousSMul ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [FirstCountableTopology E]
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]

open scoped Pointwise

/-- If the image plus a finite dimensional complement is nonmeagre, apply
I.6.47 to the sum map. The composite with the proposed linear map is continuous
since it factors through the second projection. -/
theorem Presented.continuous {s : Set E} (h : Presented E s) (f : E →ₗ[ℂ] F)
    (h0 : ∀ x ∈ s,f x = 0) {d : ℕ} (σ : (Fin d → ℂ) →ₗ[ℂ] E)
    (hb : ¬ IsMeagre (s + Set.range σ)) : Continuous f := by
  cases h with
  | @image G _ _ _ _ _ _ _ _ _ g =>
    let q := (g.coprod (LinearMap.toContinuousLinearMap σ)).restrictScalars ℝ
    have hm : ¬ IsMeagre (Set.range q) := by
      refine fun z => hb (z.mono ?_)
      rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
      exact ⟨(a,b),rfl⟩
    have hq := (ANNS.FrechetOpen.isOpenMap_of_nonmeagre q hm).isQuotientMap q.continuous
      (ANNS.FrechetOpen.surjective_of_nonmeagre q hm)
    apply hq.continuous_iff.mpr
    have he : f ∘ q = (f.comp σ) ∘ Prod.snd := by
      ext p
      change f (g p.1 + σ p.2) = f (σ p.2)
      rw [map_add,h0 _ (mem_range_self _),zero_add]
    rw [he]
    exact (f.comp σ).continuous_of_finiteDimensional.comp continuous_snd

variable {ι : Type*} [Countable ι]

omit [TopologicalSpace E] [ContinuousSMul ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [T2Space E] [FirstCountableTopology E] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] in
theorem supplement (f : E →ₗ[ℂ] F) [FiniteDimensional ℂ F] :
    ∃ d,∃ σ : (Fin d → ℂ) →ₗ[ℂ] E,∀ x,∃ z,f (σ z) = f x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  let e := (Module.finBasis ℂ f.range).equivFun
  refine ⟨_,g.comp e.symm.toLinearMap,fun x => ⟨e (f.rangeRestrict x),?_⟩⟩
  change f (g (e.symm (e _))) = f x
  rw [e.symm_apply_apply]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

theorem continuous_of_countable_images [BaireSpace E] [FiniteDimensional ℂ F]
    (f : E →ₗ[ℂ] F) (s : ι → Set E) (hp : ∀ i,Presented E (s i))
    (he : ∀ x, f x = 0 ↔ ∃ i,x ∈ s i) : Continuous f := by
  obtain ⟨d,σ,hσ⟩ := supplement f
  have hu : (⋃ i,s i + Set.range σ) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨z,hz⟩ := hσ x
    obtain ⟨i,hi⟩ := (he (x - σ z)).mp (by rw [map_sub,hz,sub_self])
    exact mem_iUnion.mpr ⟨i,_,hi,_,mem_range_self z,sub_add_cancel _ _⟩
  have hb : ∃ i,¬ IsMeagre (s i + Set.range σ) := by
    by_contra! h
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
      (hu ▸ isMeagre_iUnion h)
  obtain ⟨i,hi⟩ := hb
  exact (hp i).continuous f (fun x hx => (he x).mpr ⟨i,hx⟩) σ hi

end
end ANNS.ChapterIV.JetTopology
