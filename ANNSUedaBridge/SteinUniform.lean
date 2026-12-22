module

public import ANNSUedaBridge.SteinKernels

/-! # ANNS IV.1.43. Uniform vanishing after shrinking in the Hausdorff case. -/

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

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

/-- A single later stage works for every cocycle in the kernel at n. -/
theorem uniform_boundary (h : @T2Space (convergent C).HOne (Families.natural C)) (n : ℕ) :
    ∃ m, ∃ l : n < m,∀ v : (S.panels n).cycles,(S.panels n).toGerm v = 0 ↔
      ∃ b,(S.panels m).boundary b = S.res l.le v := by
  let I := {m : ℕ // n < m}
  let s (i : I) := S.res i.property.le ⁻¹' Set.range (S.panels i.val).boundary
  have he : ∀ v ∈ (S.panels n).toGerm.ker,∃ i,v ∈ s i := by
    intro v hv
    obtain ⟨m,hm,l,b,hb⟩ := ((eventually_gt_atTop n).and
      ((S.eventual_boundary hr hc v).mp hv)).exists
    exact ⟨⟨m,hm⟩,b,hb⟩
  obtain ⟨i,hi⟩ := uniform_stage (E := ↥(S.panels n).cycles) (S.panels n).toGerm.ker
    (S.closed_leg h n) s (fun i => S.presented_boundaries i.property.le) he
  refine ⟨i.val,i.property,fun v => ⟨fun hv => hi hv,?_⟩⟩
  exact fun hv => (S.zero_iff_boundary hr hc v).mpr ⟨i.val,i.property.le,hv⟩

/-- IV.1.43(i), written in terms of representatives on the full open unions. -/
theorem proposition_1_43_i (h : @T2Space (convergent C).HOne (Families.natural C)) (n : ℕ) :
    ∃ m, ∃ l : n < m, (S.panels n).toGerm.ker =
      ((S.panels m).onWhole.comp (S.res l.le).toLinearMap).ker := by
  obtain ⟨m,l,he⟩ := S.uniform_boundary hr hc h n
  refine ⟨m,l,?_⟩
  ext v
  exact (he v).trans ((S.panels m).onWhole_zero (S.res l.le v)).symm

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
