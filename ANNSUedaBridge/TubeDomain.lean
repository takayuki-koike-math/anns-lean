module

public import ANNSUedaBridge.TubeCofinal

/-! # ANNS IV.1.38. The three inequalities exhibit each patch as Stein. -/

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
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

namespace Tube
variable (T : Tube C)

variable [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] [T2Space X]

theorem domain (n : ℕ) : ChartDomain (T.patch n) := by
  refine ⟨⟨T.p,(T.subset n).trans T.source⟩,T.compact_closure n,?_⟩
  intro x hx hn
  have e := T.closure_subset n hx
  by_cases h : ‖T.shift x‖ < T.radius n
  · have h' : delta n ≤ ‖T.f x‖ := le_of_not_gt fun k => hn ((T.mem n).mpr ⟨e,h,k⟩)
    exact ⟨T.f,fun y hy => (T.hol y (T.subset n hy)).contMDiffWithinAt,
      (T.hol _ e).continuousAt,fun y hy => ((T.mem n).mp hy).2.2.trans_le h'⟩
  have h' : T.radius n ≤ max ‖(T.shift x).1‖ ‖(T.shift x).2‖ :=
    le_of_not_gt h
  rcases le_max_iff.mp h' with h1 | h2
  · refine ⟨fun y => (T.shift y).1,?_,(T.hol_shift e).continuousAt.fst,?_⟩
    · intro y hy
      have hh : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (@Prod.fst ℂ ℂ) (T.shift y) :=
        contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
      exact (hh.comp y (T.hol_shift (T.subset n hy))).contMDiffWithinAt
    intro y hy
    exact lt_of_le_of_lt (le_max_left _ ‖(T.shift y).2‖) (((T.mem n).mp hy).2.1.trans_le h1)
  · refine ⟨fun y => (T.shift y).2,?_,(T.hol_shift e).continuousAt.snd,?_⟩
    · intro y hy
      have hh : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (@Prod.snd ℂ ℂ) (T.shift y) :=
        contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
      exact (hh.comp y (T.hol_shift (T.subset n hy))).contMDiffWithinAt
    intro y hy
    exact lt_of_le_of_lt (le_max_right ‖(T.shift y).1‖ _) (((T.mem n).mp hy).2.1.trans_le h2)

end Tube
end Shrinking

end
end ANNS.ChapterIV.JetTopology
