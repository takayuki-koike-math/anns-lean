module

public import ANNSUedaBridge.FormalColimitFactor

/-! # ANNS IV.2.25. Uniqueness is checked on sections, before taking germs -/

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

theorem reduce_section {V : Opens J.base} (t : Model.Sec J V) (p : J.base)
    (hp : p ∈ V) (n : ℕ) :
    reduction J p n (germAt (object J) (x:=p) (U:=V) hp t) =
      level _ n (t.val ⟨p,hp⟩) :=
  (reduction_formula _ _).trans (congrArg (level _ n) (Model.value_germ J p hp t))

variable (s : Cocone (spaces J)) {u : object J ⟶ s.pt}
    (h : ∀ n, projectMap J n ≫ u = leg s n)
    {U : Opens s.pt.space}

include h

theorem pull_le (U : Opens s.pt.space) :
    pullOpen s U ≤ (Opens.map u.val.base).obj U := by
  intro p hp
  change u.val.base p ∈ U
  rw [base_of_fac s h p]
  exact hp

theorem restricted_app (t : Sections s.pt.space U) :
    Model.restrict J (homOfLE (pull_le s h U)) (u.val.c.app (op U) t) =
      sections s U t := by
  apply Subtype.ext
  funext p
  apply Tower.ext
  intro n
  have e := point_of_fac s h p.val n (germAt s.pt (x:=baseMap s p.val) p.property t)
  rw [pullAt_germ] at e
  refine (reduce_section (J:=J) (V:=(Opens.map u.val.base).obj U)
    (u.val.c.app (op U) t) p.val (pull_le s h U p.property) n).symm.trans ?_
  exact e.trans (value_sections s t p.val p.property n).symm

theorem unique : u = desc s := by
  refine maps_equal (f:=u) (g:=desc s) (base_of_fac s h) ?_
  intro p
  apply RingHom.ext
  intro a
  obtain ⟨U,k,t,rfl⟩ := s.pt.space.presheaf.exists_germ_eq a
  rw [pullAt_germ,pullAt_germ]
  have d := germAt_res (R:=object J) (x:=p) (pull_le s h U) k (u.val.c.app (op U) t)
  exact d.symm.trans
    (congrArg (germAt (object J) (x:=p) (U:=pullOpen s U) k) (restricted_app s h t))

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
