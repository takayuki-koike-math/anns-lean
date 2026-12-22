module

public import ANNSUedaBridge.SchroederFrame
public import ANNSUedaBridge.FormalLineCriterion

/-! # ANNS IV.7.3. Triviality at every order, with one compatible choice of frames. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

open Ueda.Formal

def formalSections (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) :
    S.comparison.CompatibleSections S.center := (S.formalFrame hu ha).sections

theorem all_jets (n : ℕ) :
    ((S.formalSections hu ha).jet n).Generates := (S.formalFrame hu ha).generates n

theorem normalization (a : ℂ) :
    ((S.formalSections hu ha).jet 0).part a = 1 := by
  apply Subtype.ext
  funext p
  exact S.frame_zero hu ha a p

theorem formal_analytic_gap (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
    (hn : ¬ S.germ.Linearizable) :
    InfiniteType S.center ∧
    (∃ s : S.comparison.CompatibleSections S.center,
      (∀ i, (s.jet 0).part i = 1) ∧ ∀ n, (s.jet n).Generates) ∧
    S.comparison.formalClass S.scaled.covers = 1 ∧
    ¬ S.comparison.TrivialNear S.center ∧ ¬ Line.FPLB S.center :=
  ⟨S.infinite_of_aperiodic hu ha,⟨S.formalSections hu ha,S.normalization hu ha,
    S.all_jets hu ha⟩,S.formal_trivial hu ha,(S.non_linearizable_obstructions hn).2.2.2.2.1,
    S.fails_fplb hu ha hn⟩

theorem CremerSuspension.fails {S : Data} (h : S.CremerSuspension) :
    ¬ Line.FPLB S.center := S.fails_fplb h.unit h.aperiodic h.nonlinear

theorem CremerSuspension.infinite {S : Data} (h : S.CremerSuspension) :
    InfiniteType S.center := S.infinite_of_aperiodic h.unit h.aperiodic

end Data

end
end ANNS.ChapterIV.Suspension
