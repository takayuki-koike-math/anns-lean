module

public import ANNS.ChapterIII.SteinHull
public import ANNS.ChapterIII.SpaceCoherence
public import ANNS.ChapterIII.CanonicalThickening
public import ANNS.ChapterIII.ReductionAtlas
public import Oka.ConvexUniqueness
public import Oka.ThickeningFunctions

/-! # ANNS III.2.157. Comparison with the Oka Stein condition on the reduction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 783000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

theorem reduced_separates (h : IsComplexSpace R) (a : SeparatesPoints R) :
    Oka.Grauert.Convexity.Separates (ThickModel.functions h) := by
  intro x y k
  obtain ⟨s,e⟩ := a x y k
  refine ⟨(ThickModel.projection R).hom.app (op ⊤) s,?_⟩
  rwa [reduction_value h,reduction_value h]

/-- Neither global coordinates nor lifts of reduced sections are assumed. -/
theorem SteinSpace.oka (a : SteinSpace R) (h : IsComplexSpace R) :
    Oka.Stein.IsStein (ThickModel.functions h) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  exact (Oka.Grauert.Convexity.stein_iff (ThickModel.atlas h)).mpr
    ⟨reduced_convex h a.1,reduced_separates h a.2⟩

theorem lift_reduced_global (h : IsComplexSpace R)
    (a : Oka.Stein.IsStein (ThickModel.functions h)) (s : (ThickModel.functions h).Global) :
    ∃ b : Sections R.space ⊤, ∀ x : R.space, (ThickModel.functions h).val s x =
      R.value (U := ⊤) ⟨x,trivial⟩ b := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  obtain ⟨b,rfl⟩ := (ThickModel.thickening h).map_surjective a
    ((coherentRing_iff_oka _).mp h.coherent) s
  exact ⟨b,reduction_value h b⟩

theorem reduced_hull_eq (h : IsComplexSpace R)
    (a : Oka.Stein.IsStein (ThickModel.functions h)) (K : Set R.space) :
    (ThickModel.functions h).hull K = HolomorphicHull R K := by
  refine Set.Subset.antisymm (reduced_hull_subset h K) ?_
  intro x hx s r u
  obtain ⟨b,hb⟩ := lift_reduced_global h a s
  rw [hb]
  exact hx b r fun z k ↦ (hb z ▸ u z k)

theorem stein_iff_oka (h : IsComplexSpace R) :
    SteinSpace R ↔ Oka.Stein.IsStein (ThickModel.functions h) := by
  refine ⟨fun u ↦ u.oka h,fun a ↦ ⟨?_,?_⟩⟩
  · intro K k
    rw [← reduced_hull_eq h a]
    exact a.convex K k
  · intro x y e
    obtain ⟨s,u⟩ := a.separate x y e
    obtain ⟨b,hb⟩ := lift_reduced_global h a s
    exact ⟨b,by rwa [← hb,← hb]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
