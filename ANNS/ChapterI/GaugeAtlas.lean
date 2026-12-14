module

public import ANNS.ChapterI.GaugeGlue

/-! # I.7.26 — extracting a gauge from a bundle isomorphism
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Atlas

variable {X G F ι κ α E E' : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [TopologicalSpace E]
  [TopologicalSpace E'] {p : E → X} {q : E' → X}
  (A : Atlas ι X E G F p) (B : Atlas κ X E' G F q)

/-- On a common refinement the map has the specified local G-actions.
There is no transition compatibility requirement in this definition. -/
def ActsBy (f : E → E') (D : Change A.cocycle B.cocycle α) : Prop :=
  ∀ a x (hx : x ∈ D.W a) (v : F), f (A.chartLift (D.l a) (⟨x,D.left a hx⟩,v)) =
    B.chartLift (D.r a) (⟨x,D.right a hx⟩,D.ψ a x • v)

def Isomorphic : Prop :=
  ∃ f : E ≃ₜ E', (∀ z, q (f z) = p z) ∧
    ∃ D : Change A.cocycle B.cocycle X, A.ActsBy B f D

theorem actsBy_pointCover {f : E → E'} {D : Change A.cocycle B.cocycle α}
    (h : A.ActsBy B f D) : A.ActsBy B f D.pointCover :=
  fun y x hx v ↦ h (D.cover y).choose x hx v

theorem isomorphic_of_actsBy (f : E ≃ₜ E') (hf : ∀ z, q (f z) = p z)
    (D : Change A.cocycle B.cocycle α) (h : A.ActsBy B f D) : A.Isomorphic B :=
  ⟨f,hf,D.pointCover,A.actsBy_pointCover B h⟩

theorem chartLift_eq_iff (i j : ι) (x : X) (hi : x ∈ A.cocycle.U i)
    (hj : x ∈ A.cocycle.U j) (v w : F) :
    A.chartLift i (⟨x,hi⟩,v) = A.chartLift j (⟨x,hj⟩,w) ↔
      v = A.transition i j x • w := by
  have h := A.gluingMap_eq_iff ⟨i,⟨x,hi⟩,v⟩ ⟨j,⟨x,hj⟩,w⟩
  exact h.trans ⟨fun h' ↦ h'.2,fun h' ↦ ⟨rfl,h'⟩⟩

/-- Appendix p.843. Faithfulness recovers the equation in the structure group
from equality on every element of the fiber. -/
theorem compatible_of_actsBy {f : E → E'} {D : Change A.cocycle B.cocycle α}
    (h : A.ActsBy B f D) : D.Compatible := by
  rw [D.compatible_iff]
  intro a b x ha hb
  apply eq_of_smul_eq_smul (α := F)
  intro v
  rw [mul_smul,mul_smul]
  have hl := (A.chartLift_eq_iff (D.l a) (D.l b) x (D.left a ha)
    (D.left b hb) (A.transition (D.l a) (D.l b) x • v) v).mpr rfl
  have hr := congrArg f hl
  rw [h a x ha,h b x hb] at hr
  exact (B.chartLift_eq_iff _ _ x (D.right a ha) (D.right b hb) _ _).mp hr

theorem gauge_of_isomorphic (h : A.Isomorphic B) : GaugeRelated A.cocycle B.cocycle := by
  obtain ⟨f,_,D,hD⟩ := h
  exact ⟨D,A.compatible_of_actsBy B hD⟩

variable [ContinuousSMul G F] [IsTopologicalGroup G]

def ofChange (D : Change A.cocycle B.cocycle α) (h : D.Compatible) : E ≃ₜ E' :=
  A.reconstructedHomeomorph.symm.trans ((D.glue h).trans B.reconstructedHomeomorph)

theorem ofChange_over (D : Change A.cocycle B.cocycle α) (h : D.Compatible) (z : E) :
    q (A.ofChange B D h z) = p z := by
  change q (B.reconstructedHomeomorph (D.glue h (A.reconstructedHomeomorph.symm z))) = _
  rw [B.reconstructedHomeomorph_projection,D.glue_over h,← A.reconstructedHomeomorph_projection,
    Homeomorph.apply_symm_apply]

omit [IsTopologicalGroup G] in
theorem reconstruction_lift (i : ι) (x : X) (hi : x ∈ A.cocycle.U i) (v : F) :
    A.reconstructedHomeomorph (A.cocycle.chartLift i (⟨x,hi⟩,v)) =
      A.chartLift i (⟨x,hi⟩,v) :=
  A.reconstructedHomeomorph_gluingMap ⟨i,⟨x,hi⟩,v⟩

theorem actsBy_ofChange (D : Change A.cocycle B.cocycle α) (h : D.Compatible) :
    A.ActsBy B (A.ofChange B D h) D := by
  intro a x hx v
  rw [← A.reconstruction_lift]
  simp only [ofChange,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rw [D.glue_lift h a x hx v,B.reconstruction_lift]

theorem isomorphic_of_gauge (h : GaugeRelated A.cocycle B.cocycle) : A.Isomorphic B := by
  obtain ⟨D,hD⟩ := h
  exact ⟨A.ofChange B D hD,A.ofChange_over B D hD,D,A.actsBy_ofChange B D hD⟩

theorem isomorphic_iff : A.Isomorphic B ↔ GaugeRelated A.cocycle B.cocycle :=
  ⟨A.gauge_of_isomorphic B,A.isomorphic_of_gauge B⟩

end ANNS.CousinData.Atlas
