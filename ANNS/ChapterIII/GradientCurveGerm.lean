module

public import ANNS.ChapterIII.GradientCurvePrime
public import ANNS.ChapterIII.AnalyticGermClosure
public import ANNS.ChapterIII.BranchDimensionFinite
public import ANNS.ChapterIII.OpenGermDimension

/-! # ANNS III.2.57. Curve selection at the level of analytic germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter Function
open scoped Topology Manifold ContDiff Classical ENNReal 
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ComplexGeometry.AnalyticGeometry AnalyticGeometry.Branches
open AnalyticGeometry.Dimension LocRingSpC
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {A B D : Set R.space} {n m : ℕ}

theorem germ_ne_bot (hx : x ∈ A) : setGerm R x A ≠ ⊥ := by
  intro he
  have hs : setGerm R x A ≤ setGerm R x ∅ := he.le
  exact (set_le.mp hs).self_of_nhds hx

theorem closure_diff_iff :
    x ∈ closure (A \ B) ↔ ¬ setGerm R x A ≤ setGerm R x B := by
  rw [mem_closure_iff_frequently,set_le]
  simp only [Filter.Frequently,Set.mem_sdiff,not_and,not_not]

/-- A noncontainment of two analytic germs in a complex space through x
is witnessed by a germ of dimension at most one. -/
theorem curve_germ (h : IsComplexSpace R)
    (ha : Analytic R x (setGerm R x A)) (hb : Analytic R x (setGerm R x B))
    (hx : x ∈ B) (hd : x ∈ closure (A \ B)) :
    ∃ D : Set R.space, Analytic R x (setGerm R x D) ∧ x ∈ D ∧
      ofGerm R x (setGerm R x D) ≤ 1 ∧
      (∀ᶠ y in 𝓝 x, y ∈ D → y ∈ A) ∧ x ∈ closure (D \ B) := by
  have hn := (closure_diff_iff (R := R)).mp hd
  have hi := mt (Branches.reverse h hb).mpr hn
  obtain ⟨f,hf,hf'⟩ := Set.not_subset.mp hi
  have := h.noetherian x
  have hm : f ∈ IsLocalRing.maximalIdeal (LocalRing R x) :=
    IsLocalRing.le_maximalIdeal (mt (proper_iff _).mp (germ_ne_bot hx)) hf
  have hnf : f ∉ (germIdeal R x (setGerm R x A)).radical := by
    rwa [(Branches.germ_radical _).radical]
  obtain ⟨P,hP,hpr,hnp,hpd⟩ := curve_prime hnf hm
  obtain ⟨D,hD⟩ := representative (zeroGerm h P)
  have he : germIdeal R x (setGerm R x D) = P := by
    rw [hD,theorem_2_37 h,hpr.radical]
  have hda : Analytic R x (setGerm R x D) := hD.symm ▸ zero_analytic h P
  refine ⟨D,hda,hda.point (mt (proper_iff _).mpr (he ▸ hpr.ne_top)),?_,?_,?_⟩
  · rwa [ofGerm,he]
  · exact set_le.mp ((Branches.reverse h ha).mpr (he.symm ▸ hP))
  · apply (closure_diff_iff (R := R)).mpr
    intro hle
    exact hnp (he ▸ ((Branches.reverse h hb).mp hle hf))

end ANNS.ChapterIII.GradientGraph



