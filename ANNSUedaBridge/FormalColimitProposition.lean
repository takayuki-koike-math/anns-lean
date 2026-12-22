module

public import ANNSUedaBridge.FormalColimitUniversal

/-! # ANNS IV.2.25. The inverse-limit comparison on every inverse image open -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Colimit

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J : DefiningIdeal R}
    {m n : ℕ}

variable (s : Cocone (spaces J))

/-- Each pullback is indexed on the open lying above the same target open. -/
theorem legOpen_eq (n : ℕ) (U : Opens s.pt.space) :
    legOpen s n U = centerPre J n (pullOpen s U) := by
  ext q
  change (leg s n).val.base q ∈ U ↔ baseMap s (center J n q) ∈ U
  exact iff_of_eq (congrArg (fun p => p ∈ U) (base_eq s n (center J n q)))

theorem order_sections (n : ℕ) {U : Opens s.pt.space} (t : Sections s.pt.space U) :
    JetStage.restrict J n (eqToHom (legOpen_eq s n U))
      (cut J n (pullOpen s U) (sections s U t)) = readLeg s n t := by
  apply Subtype.ext
  funext q
  exact point_germ s n (p:=center J n q.val) ((legOpen_eq s n U).le q.property) t

/-- On every open of the target the section map is the unique one with
the prescribed pullbacks on the finite analytic spaces. -/
theorem sections_iff {U : Opens s.pt.space} (t : Sections s.pt.space U)
    (a : Model.Sec J (pullOpen s U)) :
    a = sections s U t ↔
      ∀ n, JetStage.restrict J n (eqToHom (legOpen_eq s n U))
        (cut J n (pullOpen s U) a) = readLeg s n t := by
  constructor
  · rintro rfl n
    exact order_sections s n t
  intro h
  apply Subtype.ext
  funext p
  apply Tower.ext
  intro n
  exact congrArg (fun v : JetStage.Sec J n (legOpen s n U) =>
    v.val ⟨centerPoint J n p.val,leg_mem s n p.property⟩)
    ((h n).trans (order_sections s n t).symm)

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
