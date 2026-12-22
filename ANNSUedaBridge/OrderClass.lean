module

public import ANNSUedaBridge.OrderNormalization

/-! # ANNS IV.8.3. The class in (312) and the fixed-frame obstruction in sheaf cohomology. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J : Type} {Ω : Set X} {n : ℕ} {A : System C J Ω}
namespace System
variable [T2Space X] (h : interior C = ∅)

variable (ho : A.Order (n+1))

def logarithmicClass (ho : A.Order (n+1)) := (normalizedCycle h ho).cohomology

theorem matched_logarithm : logarithmicClass h ho = onH C n normalization (uedaObs h ho) := by
  rw [uedaObs_eq,onH_cycle]
  rfl

theorem logarithmicClass_zero : logarithmicClass h ho = 0 ↔ (orderFrame h ho).Lifts := by
  rw [matched_logarithm,onH_zero _ normalization_ne,uedaObs_zero]

/-- The last assertion in IV.8.3. For *any* representatives of the leading
coefficients in (311), the negative coefficients in (312) represent Obs. -/
theorem class_312 (c : Cycle (degree C n) ((A.ueda h).patches C))
    (he : ∀ i j (p : C) (hi : p ∈ (A.ueda h).patches C i) (hj : p ∈ (A.ueda h).patches C j),
      ∃ f : Stalk p.val, A.Leading (i := i) (j := j) ⟨p.property,hi,hj⟩ (n+1) f ∧
        c.val i j p hi hj = -Ideal.Quotient.mk _ (f * germ A.toCover i p.val hi ^ (n+1))) :
    c.cohomology = uedaObs h ho ∧
      logarithmicClass h ho = onH C n normalization c.cohomology := by
  have e : c = errorCycle h ho := by
    have heq : c.val = (errorCycle h ho).val := by
      funext i j p hi hj
      obtain ⟨f,hf,ef⟩ := he i j p hi hj
      exact ef.trans (error_value_312 h ho i j p hi hj hf).symm
    cases c
    cases e : errorCycle h ho
    rw [e] at heq
    cases heq
    rfl
  rw [e,matched_logarithm,uedaObs_eq]
  exact ⟨rfl,rfl⟩

theorem obstruction_of_first (hf : A.FirstFailure h (n+1)) :
    uedaObs h ho ≠ 0 ∧ logarithmicClass h ho ≠ 0 := by
  have hne : ¬ (orderFrame h ho).Lifts := fun ⟨t,ht,_⟩ => hf.2.2 ⟨t,ht⟩
  exact ⟨(uedaObs_zero h ho).not.mpr hne,(logarithmicClass_zero h ho).not.mpr hne⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
