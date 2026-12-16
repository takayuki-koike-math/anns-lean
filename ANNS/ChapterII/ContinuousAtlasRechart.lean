module

public import ANNS.ChapterII.ContinuousAtlasSmoothClasses

/-! # ANNS II.3.87. Smooth frames on the given total space

Pulling the new trivializations back along the obtained homeomorphism
retains the original total space, topology, projection and continuous
linear structure. The identity acts by changes of frame.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical ContDiff Manifold

namespace ANNS.ChapterII.ContinuousAtlas.Smooth
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SmoothExponentialSequence
attribute [local instance] has_ext

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι κ τ : Type} {U : ι → Opens X}

variable {E} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Y → X} {q : Z → X}

def pullAtlas (B : Atlas κ X Z ℂˣ ℂ q) (f : Y ≃ₜ Z) : Atlas κ X Y ℂˣ ℂ (q ∘ f) where
  trivialization i := (B.trivialization i).compHomeomorph f
  cover := B.cover
  transition := B.transition
  continuousOn_transition := B.continuousOn_transition
  transition_formula i j x hi hj v := by
    change B.trivialization i
      (f (f.symm ((B.trivialization j).toOpenPartialHomeomorph.symm (x,v)))) = _
    rw [Homeomorph.apply_symm_apply]
    exact B.transition_formula i j x hi hj v

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem transfer (A : Atlas ι X Y ℂˣ ℂ p) (B : Atlas κ X Z ℂˣ ℂ q)
    (hb : SmoothTransitions E B.cocycle) (h : A.Isomorphic B) :
    ∃ C : Atlas κ X Y ℂˣ ℂ p, SmoothTransitions E C.cocycle ∧
      ∃ D : Change A.cocycle C.cocycle X, A.ActsBy C id D := by
  obtain ⟨f,hf,D,hD⟩ := h
  have he : p = q ∘ f := (funext hf).symm
  subst p
  refine ⟨pullAtlas B f,hb,D,?_⟩
  intro a x hx v
  change A.chartLift (D.l a) (⟨x,D.left a hx⟩,v) =
    f.symm (B.chartLift (D.r a) (⟨x,D.right a hx⟩,D.ψ a x • v))
  exact f.eq_symm_apply.mpr (hD a x hx v)

variable [T2Space X] [SigmaCompactSpace X]

theorem example_3_87_rechart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    (P : Presentation X ℂˣ ℂ) :
    ∃ (κ : Type) (C : Atlas κ X P.Total ℂˣ ℂ P.projection), SmoothTransitions E C.cocycle ∧
      ∃ D : Change P.atlas.cocycle C.cocycle X, P.atlas.ActsBy C id D := by
  obtain ⟨Q,hQ⟩ := example_3_87_exists E P
  exact ⟨Q.val.Index,transfer P.atlas Q.val.atlas Q.property hQ⟩

end ANNS.ChapterII.ContinuousAtlas.Smooth
