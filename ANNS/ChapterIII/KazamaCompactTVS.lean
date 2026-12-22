module

public import ANNS.ChapterIII.KazamaCompactOne
public import ANNS.ChapterIII.KazamaSheafRestriction

/-! # ANNS III.2.199. Topological vector spaces without any closed-range hypothesis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 865000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

section TVS
variable {E D : Type} [AddCommGroup E] [AddCommGroup D] [Module ℂ E] [Module ℂ D]
  [TopologicalSpace E] [TopologicalSpace D] [IsTopologicalAddGroup D] [ContinuousSMul ℂ D]

theorem induced_tvs (e : E →ₗ[ℂ] D) (h : IsEmbedding e) :
    IsTopologicalAddGroup E ∧ ContinuousSMul ℂ E := by
  have a : Continuous (fun x : E × E => x.1 + x.2) := by
    apply h.continuous_iff.mpr
    exact ((h.continuous.comp continuous_fst).add
      (h.continuous.comp continuous_snd)).congr fun x => (map_add e x.1 x.2).symm
  have n : Continuous (fun x : E => -x) := by
    apply h.continuous_iff.mpr
    exact h.continuous.neg.congr fun x => (map_neg e x).symm
  have b : Continuous (fun x : ℂ × E => x.1 • x.2) := by
    apply h.continuous_iff.mpr
    exact (continuous_fst.smul (h.continuous.comp continuous_snd)).congr
      fun x => (map_smul e x.1 x.2).symm
  exact ⟨{ continuous_add := a, continuous_neg := n },⟨b⟩⟩

end TVS

theorem section_tvs (W : Opens (Total A hu)) :
    let _ := sectionTop A hu W
    IsTopologicalAddGroup (O A hu W) ∧ ContinuousSMul ℂ (O A hu W) := by
  let _ := sectionTop A hu W
  exact induced_tvs (asFunction A hu W) (asFunction_embedding A hu W)

theorem zero_tvs :
    let _ := zeroTopology A hu c
    IsTopologicalAddGroup (sheafH A hu U 0) ∧ ContinuousSMul ℂ (sheafH A hu U 0) ∧
      T2Space (sheafH A hu U 0) := by
  let _ := zeroTopology A hu c
  let e := sheafZero A hu c
  have h := e.toHomeomorph.isEmbedding
  exact ⟨(induced_tvs e.toLinearEquiv.toLinearMap h).1,
    (induced_tvs e.toLinearEquiv.toLinearMap h).2,h.t2Space⟩

theorem one_tvs :
    let _ := oneTopology A hu c
    IsTopologicalAddGroup (sheafH A hu U 1) ∧ ContinuousSMul ℂ (sheafH A hu U 1) := by
  let _ := oneTopology A hu c
  let e := sheafOne A hu c
  exact induced_tvs e.toLinearEquiv.toLinearMap e.toHomeomorph.isEmbedding

theorem hausdorff_one_iff (k : Nonresonant u) :
    let _ := oneTopology A hu circular_star
    T2Space (sheafH A hu starPlane 1) ↔ Bound u := by
  let _ := oneTopology A hu circular_star
  let e := (sheafOne A hu circular_star).toHomeomorph
  exact Iff.trans ⟨fun _ => e.symm.isEmbedding.t2Space,fun _ => e.isEmbedding.t2Space⟩
    (hausdorff_iff (circular_star hu) hu k)

end ANNS.ChapterIII.Kazama.Suspension
