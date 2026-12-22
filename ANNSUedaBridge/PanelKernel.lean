module

public import ANNSUedaBridge.ResidualFactor

/-! # ANNS IV.2.27. The actual kernel is the countable union of the projected solution spaces. -/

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

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

variable {D : Panels C} {A : Cover C J Ω}
namespace Selection
variable (S : D.Selection A)


theorem kernel_of_solution {u : D.cycles} (hu : u ∈ S.solutions n) : D.toJet n u = 0 := by
  obtain ⟨b,c,h⟩ := hu
  have hm (a d : S.val) : S.Matches u b a d n :=
    S.matches_of_factor u b a d (c a d) (fun x ha hd =>
      (S.residual_at u b a d x ha hd).trans (h a d x ha hd))
  rw [← D.finite_class,← (D.finiteCycle u n).over_class S.covers S.refines,
    Cycle.zero_iff_glues]
  let g (a : S.val) : (convergent C).group (S.tr a) :=
    ⟨fun x => stalk (b a) x.val.val x.property,fun p =>
      ⟨S.window a,(S.window a).isOpen,p.property,lift (b a).val,regular _,fun _ _ => rfl⟩⟩
  exact ⟨fun a => ⟨fun p => projection n p.val ((g a).val p), projects n (g a).property⟩,
    fun a d p ha hd => hm a d p ha hd⟩

theorem solution_of_matches (h : interior C = ∅) (u : D.cycles) (b : S.Vertices)
    (hb : ∀ a d,S.Matches u b a d n) : u ∈ S.solutions n := by
  choose c hc using fun a d => S.factor_of_matches u b a d h (hb a d)
  refine ⟨b,c,fun a d x ha hd => ?_⟩
  rw [← S.residual_at u b a d x ha hd]
  exact hc a d x ha hd

end Selection

theorem kernel_iff (D : Panels C) (A : Cover C J Ω) (hc : IsCompact C)
    (h : interior C = ∅) (n : ℕ) (u : D.cycles) :
    D.toJet n u = 0 ↔ ∃ s : D.Selection A,u ∈ s.solutions n := by
  refine ⟨fun e => ?_,fun ⟨s,hs⟩ => s.kernel_of_solution hs⟩
  rw [← D.finite_class,Cycle.zero_iff_glues] at e
  obtain ⟨b,hb⟩ := e
  obtain ⟨s,f,hf⟩ := D.simultaneous A hc b
  refine ⟨s,s.solution_of_matches h u f ?_⟩
  intro a d p ha hd
  exact (hf a p ha).trans ((hb _ _ p (s.le a ha) (s.le d hd)).trans
    (congrArg (_ + ·) (hf d p hd).symm))

end Panels

end
end ANNS.ChapterIV.JetTopology
