module

public import ANNSUedaBridge.GermCoordinates

/-! # ANNS IV.2.27. IV.1.40 for any two countable families representing all classes. -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open scoped Panels Functions
namespace Families
variable {ι : Type} (P : ι → Panels C)

/-- The family represents every degree-one class on the germ space. -/
def Generates (P : ι → Panels C) : Prop :=
  ∀ x : (convergent C).HOne,∃ i,∃ v : (P i).cycles, (P i).toGerm v = x

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

theorem descend [Countable ι] (h : Generates P) (D : Panels C)
    {Y : Type*} [TopologicalSpace Y] (f : (convergent C).HOne → Y)
    (hf : ∀ i,Continuous (f ∘ (P i).toGerm)) : Continuous (f ∘ D.toGerm) := by
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  let J := fun i => (D.common (P i)).Selection A
  let rel (i : ι) (s : J i) : Set (D.cycles × (P i).cycles) :=
    (D.difference (P i)) ⁻¹' s.exactSolutions
  have hrel (i : ι) (s : J i) : Presented (D.cycles × (P i).cycles) (rel i s) :=
    Presented.pull (E := ↥D.cycles × ↥(P i).cycles) (F := ↥(D.common (P i)).cycles)
      s.present_exact (D.difference (P i))
  have hiff (i : ι) (x : D.cycles) (y : (P i).cycles) :
      D.toGerm x = (P i).toGerm y ↔ ∃ s,(x,y) ∈ rel i s := by
    rw [← sub_eq_zero,← Panels.difference_class]
    exact (D.common (P i)).exact_iff A hc _
  refine descend_countable (E := ↥D.cycles) (F := fun i => ↥(P i).cycles)
    (J := J) rel hrel ?_ (fun i => f ∘ (P i).toGerm) hf ?_
  · intro x
    obtain ⟨i,y,hy⟩ := h (D.toGerm x)
    obtain ⟨s,hs⟩ := (hiff i x y).mp hy.symm
    exact ⟨i,s,y,hs⟩
  intro i s x y hs
  exact congrArg f ((hiff i x y).mpr ⟨s,hs⟩)



/-- IV.1.40 for a countable family realizing all classes. No common indexed
refinement of the two sequences is required. -/
theorem equal_all [Countable ι] (h : Generates P) :
    topology P = topology (id : Panels C → Panels C) := by
  have e (p : Seminorm ℂ (convergent C).HOne) :
      (∀ i, Continuous (p.comp (P i).toGerm)) ↔ ∀ D : Panels C,Continuous (p.comp D.toGerm) :=
    ⟨fun hp D => descend P hr hc h D p hp,fun h i => h (P i)⟩
  have f : (fun p : Seminorm ℂ (convergent C).HOne => ∀ i,Continuous (p.comp (P i).toGerm)) =
      (fun p : Seminorm ℂ (convergent C).HOne => ∀ D : Panels C,Continuous (p.comp D.toGerm)) :=
    funext fun p => propext (e p)
  unfold topology finalTopology tests
  rw [f]
  rfl

theorem proposition_1_40 [Countable ι] (h : Generates P)
    {κ : Type} [Countable κ] (Q : κ → Panels C) (k : Generates Q) :
    topology P = topology Q :=
  (equal_all P hr hc h).trans (equal_all Q hr hc k).symm

end Families

end
end ANNS.ChapterIV.JetTopology
