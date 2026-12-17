module

public import ANNS.ChapterIII.LeafCentered
public import ANNS.ChapterIII.RealComplexStructure

/-! # ANNS III.2.10. The real manifold tangent map and TM ∩ J(TM) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable (h : A.Pure n)

/-- The two real tangent equations defining HM inside the actual tangent space. -/
def HM (x : X) (ρ : H n → ℝ) :
    letI := h.charted
    Set (TangentSpace 𝓘(ℝ,H n) x) :=
  letI := h.charted
  let dρ := (fderiv ℝ ρ (h.coord x x)).comp (tangentSpaceCastModel 𝓘(ℝ,H n) x).toContinuousLinearMap
  {v | dρ v = 0 ∧ dρ (h.complexStructure x v) = 0}

theorem mem_HM (x : X) {ρ : H n → ℝ} (hr : DifferentiableAt ℝ ρ (h.coord x x)) :
    letI := h.charted
    ∀ v, v ∈ HM h x ρ ↔ tangentSpaceCastModel 𝓘(ℝ,H n) x v ∈ tangent ρ (h.coord x x) := by
  let := h.charted
  intro v
  rw [formula_102 hr]
  let e := tangentSpaceCastModel 𝓘(ℝ,H n) x
  have he : e (h.complexStructure x v) = I • e v :=
    Complexification.rotation_apply e.toLinearEquiv v
  change _ = _ ∧ fderiv ℝ ρ _ (e (h.complexStructure x v)) = 0 ↔ _
  rw [he]
  rfl

variable [ChartedSpace E L] {M : Set X}

theorem mfderiv_immersion (p : L) :
    letI := h.charted
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,H n) ∞ ι p →
    ∀ v, tangentSpaceCastModel 𝓘(ℝ,H n) (ι p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H n) ι p v) =
      fderiv ℝ (h.coord (ι p) ∘ ι ∘ (chartAt E p).symm)
        (chartAt E p p) (tangentSpaceCastModel 𝓘(ℝ,E) p v) := by
  let := h.charted
  intro hs v
  rw [mfderiv,ite_eq_left (hs.mdifferentiableAt (by simp)),modelWithCornersSelf_coe,
    range_id,fderivWithin_univ]
  rfl

theorem Integral.of_mfderiv [IsManifold 𝓘(ℝ,E) ∞ L] :
    letI := h.charted
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H n) ∞ ι →
    (∀ p, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H n) ι p)) →
    (∀ p, ∃ ρ, Defines (hypersurface (h.coord (ι p)) M) 2 ρ (h.coord (ι p) (ι p)) ∧
      range (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H n) ι p) = HM h (ι p) ρ) →
    Integral E A M ι n := by
  let := h.charted
  intro hs hi ht
  apply Integral.of_centered h hs.continuous
  intro p
  have hd := (contMDiffAt_iff.mp (hs p)).2
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hd
  let d := tangentSpaceCastModel 𝓘(ℝ,H n) (ι p)
  let a := tangentSpaceCastModel 𝓘(ℝ,E) p
  have he := mfderiv_immersion h p (hs p)
  refine ⟨hd,?_,?_⟩
  · intro u v huv
    obtain ⟨u,rfl⟩ := a.surjective u
    obtain ⟨v,rfl⟩ := a.surjective v
    rw [← he,← he] at huv
    exact congrArg a (hi p (d.injective huv))
  · obtain ⟨ρ,hr,hρ⟩ := ht p
    have h₀ : ContDiffAt ℝ 2 ρ (h.coord (ι p) (ι p)) := hr.regularity.self_of_nhds
    refine ⟨ρ,?_,?_⟩
    · simp only [Function.comp_apply,(chartAt E p).left_inv (mem_chart_source E p)]
      exact hr
    intro v
    obtain ⟨v,rfl⟩ := d.surjective v
    rw [Function.comp_apply,Function.comp_apply,(chartAt E p).left_inv (mem_chart_source E p),
      ← mem_HM h _ (h₀.differentiableAt (by simp)),← hρ]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,(he u).symm⟩
    · rintro ⟨u,hu⟩
      obtain ⟨u,rfl⟩ := a.surjective u
      exact ⟨u,d.injective ((he u).trans hu)⟩

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
