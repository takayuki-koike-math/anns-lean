module

public import ANNSUedaBridge.FormalColimitPoint

/-! # ANNS IV.2.25. Reading a finite pullback as a regular section on the common support -/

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

abbrev pullOpen (U : Opens s.pt.space) := (Opens.map (baseMap s)).obj U

abbrev legOpen (n : ℕ) (U : Opens s.pt.space) := (Opens.map (leg s n).val.base).obj U

variable {U : Opens s.pt.space} {p : J.base}

theorem leg_mem (n : ℕ) (h : p ∈ pullOpen s U) : centerPoint J n p ∈ legOpen s n U := by
  change (leg s n).val.base (centerPoint J n p) ∈ U
  rw [base_eq]
  exact h

/-- A section on the actual n-th analytic jet, expressed in local quotient
coordinates by the existing equivalence of sections. -/
def readLeg (n : ℕ) (t : Sections s.pt.space U) : JetStage.Sec J n (legOpen s n U) :=
  (quotientSections J n _).symm ((leg s n).val.c.app (op U) t)

theorem germ_readLeg (n : ℕ) (h : p ∈ pullOpen s U) (t : Sections s.pt.space U) :
    analyticStalk J n p ((readLeg s n t).val ⟨centerPoint J n p,leg_mem s n h⟩) =
      analyticPull s n p (germAt s.pt (x:=baseMap s p) h t) := by
  have e := finite_germ J n (centerPoint J n p) (leg_mem s n h) (readLeg s n t)
  unfold readLeg at e
  rw [RingEquiv.apply_symm_apply] at e
  exact e.symm.trans (pullAt_germ (leg s n) (base_eq s n p) h t).symm

theorem point_germ (n : ℕ) (h : p ∈ pullOpen s U) (t : Sections s.pt.space U) :
    pointPull s n p (germAt s.pt (x:=baseMap s p) h t) =
      (readLeg s n t).val ⟨centerPoint J n p,leg_mem s n h⟩ := by
  apply (analyticStalk J n p).injective
  rw [analytic_point,germ_readLeg]

def atOrder (n : ℕ) (t : Sections s.pt.space U) : JetStage.Family J n (pullOpen s U) :=
  fun p => pointPull s n p.val (germAt s.pt (x:=baseMap s p.val) p.property t)

theorem atOrder_regular (n : ℕ) (t : Sections s.pt.space U) :
    JetStage.Regular J n (U:=pullOpen s U) (atOrder s n t) := by
  intro p
  obtain ⟨B,v,h,e⟩ := (readLeg s n t).property ⟨centerPoint J n p.val,leg_mem s n p.property⟩
  have hc : Continuous (centerPoint J n) :=
    (sameCenter (R:=R) (thick_support J n).symm).hom.continuous
  refine ⟨B,v,h,?_⟩
  filter_upwards [hc.continuousAt (x:=p.val) |>.eventually e] with y hy
  intro k b
  exact (point_germ s n k t).trans (hy (leg_mem s n k) b)

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
