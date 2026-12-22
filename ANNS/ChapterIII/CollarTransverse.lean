module

public import ANNS.ChapterIII.CollarDisplacement

/-! # ANNS III.2.158. A global family transverse to a compact regular level -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {P Q : X × ℝ → X}

/-- Compactness turns the local coordinate displacements into a
    single transverse family, without a pure dimension assumption. -/
theorem transversal [T2Space X] (d : Coordinates A) (l : Smooth A v) (k : IsCompact K)
    (r : ∀ x ∈ K, Regular A v x) :
    ∃ P, Motion A P ∧ (∀ x, 0 ≤ speed v P x) ∧ ∀ x ∈ K, 0 < speed v P x := by
  refine k.induction_on (p := fun S => ∃ P, Motion A P ∧
    (∀ x, 0 ≤ speed v P x) ∧ ∀ x ∈ S, 0 < speed v P x) ?_ ?_ ?_ ?_
  · exact ⟨_,Motion.zero A,fun _ => by simp [speed],by simp⟩
  · rintro S T i ⟨P,h,g,b⟩
    exact ⟨P,h,g,fun _ hx => b _ (i hx)⟩
  · rintro S T ⟨P,h,g,b⟩ ⟨Q,u,j,y⟩
    refine ⟨follow Q P,u.comp h,fun x => ?_,fun x hx => ?_⟩
    · rw [u.speed_follow h l d]
      exact add_nonneg (g _) (j _)
    rw [u.speed_follow h l d]
    rcases hx with hx|hx
    · exact add_pos_of_pos_of_nonneg (b _ hx) (j _)
    exact add_pos_of_nonneg_of_pos (g _) (y _ hx)
  intro x hx
  obtain ⟨P,S,h,o,m,b,c⟩ := local_push d l (r _ hx)
  exact ⟨S,mem_nhdsWithin_of_mem_nhds (o.mem_nhds m),P,h,b,c⟩

end ANNS.ChapterIII.Bumping.Collar
