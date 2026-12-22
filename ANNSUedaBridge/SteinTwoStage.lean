module

public import ANNSUedaBridge.TwoStageImage
public import ANNSUedaBridge.SteinAdmissibleMaps

/-! # ANNS IV.1.36. The two topological linear isomorphisms in (275). -/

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

open scoped QuotientGroup

theorem surjective_germ_iff (n : ℕ) :
    Surjective (S.panels n).germ ↔ Surjective (S.panels n).toGerm := by
  constructor
  · intro h x
    obtain ⟨z,rfl⟩ := h x
    obtain ⟨v,rfl⟩ := (S.panels n).boundaries.mkQ_surjective z
    exact ⟨v,rfl⟩
  intro h x
  obtain ⟨v,rfl⟩ := h x
  exact ⟨(S.panels n).toCohom v,rfl⟩

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

/-- IV.1.36 (275) and IV.1.43(ii) on every fully admissible pair.
The first equivalence uses the quotient topology, the second the induced
topology on the image in the later stage. -/
theorem formula_275 (hf : FiniteDimensional ℂ (convergent C).HOne) (l : n < m)
    (h : S.Full l) :
    let _ := Families.natural C
    ∃ e : ((S.panels n).Cohom ⧸ (S.stageMap l.le).ker) ≃L[ℂ] (S.stageMap l.le).range,
    ∃ q : (S.stageMap l.le).range ≃L[ℂ] (convergent C).HOne,
      (∀ x,(e ((S.stageMap l.le).ker.mkQ x)).val = S.stageMap l.le x) ∧
      ∀ z,q z = (S.panels m).germ z.val := by
  let _ := Families.natural C
  let _ := Families.group (id : Panels C → Panels C)
  let _ := Families.convex (id : Panels C → Panels C)
  let _ := Families.corollary_1_42 (id : Panels C → Panels C) hr hc hf
  let q := TwoStage.imageIso (S.stageMap l.le) (S.panels n).germ (S.panels m).germ
    (S.stageMap_germ l.le) ((S.ker_eq_iff l).mp h.1) ((S.surjective_germ_iff n).mpr h.2)
    (S.panels m).germ_continuous
  exact ⟨TwoStage.quotientIso _ (S.stageMap_continuous l.le) q,q,fun _ => rfl,fun _ => rfl⟩

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
