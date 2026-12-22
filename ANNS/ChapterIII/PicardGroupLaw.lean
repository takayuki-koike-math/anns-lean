module

public import ANNS.ChapterIII.PicardTranslation
public import ANNS.ChapterIII.UnderlyingSmooth

/-! # ANNS III.2.138. Holomorphic group operations in local lifts of the quotient coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open ANNS ANNS.ChapterIII.ComplexTangent
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] {m n : ℕ}
    (C : AdditiveCovering (H n) X) (D : AdditiveCovering (H m) X)


theorem admitted (p : H n) : (atlas C).Admits (localChart C p) := by
  intro x hx
  have t := transition C C (ContinuousLinearEquiv.refl ℂ _) (fun _ => rfl)
  exact ⟨t _ _ ((atlas C).mem x) hx,t _ _ hx ((atlas C).mem x)⟩

theorem inverse_at (p : H n) : C.liftChart p (C.projection p) = p := by
  have h : p ∈ (C.liftChart p).target :=
    C.local_homeomorph.self_mem_localInverseAt_target
  have e := (C.liftChart p).right_inv h
  rw [C.liftChart_symm] at e
  exact e

theorem good_iff (f : X → ℂ) (p : H n) :
    (atlas C).Good f (C.projection p) ↔ AnalyticAt ℂ (f ∘ C.projection) p := by
  have h : C.projection p ∈ (localChart C p).e.source :=
    C.local_homeomorph.apply_self_mem_localInverseAt_source
  rw [Atlas.good_iff (admitted C p) h]
  change AnalyticAt ℂ (f ∘ (C.liftChart p).symm) (C.liftChart p (C.projection p)) ↔ _
  rw [inverse_at,C.liftChart_symm]

theorem read_lift (p z : H n) (hz : C.projection z ∈ (C.liftChart p).source) :
    AnalyticAt ℂ (C.liftChart p ∘ C.projection) z := by
  let U := C.projection ⁻¹' (C.liftChart p).source
  have ho : IsOpen U := (C.liftChart p).open_source.preimage C.local_homeomorph.continuous
  have hc : ContinuousOn (C.liftChart p ∘ C.projection) U :=
    (C.liftChart p).continuousOn.comp C.local_homeomorph.continuous.continuousOn
      (fun _ hx => hx)
  have he : ∀ x ∈ U,C.projection ((C.liftChart p ∘ C.projection) x) = C.projection x := by
    intro x hx
    have a := (C.liftChart p).left_inv (show C.projection x ∈ _ from hx)
    rw [C.liftChart_symm] at a
    exact a
  exact (analyticAt_id.add analyticAt_const).congr
    (C.lift_eventually_translation ho hc he hz).symm

theorem analytic_add (p z w : H n) (hz : C.projection z + C.projection w ∈ (C.liftChart p).source) :
    AnalyticAt ℂ (fun t : H n × H n => C.liftChart p (C.projection t.1 + C.projection t.2))
      (z,w) := by
  have hf : AnalyticAt ℂ (fun t : H n × H n => t.1 + t.2) (z,w) :=
    analyticAt_fst.add analyticAt_snd
  have h := (read_lift C p (z+w) (by rw [map_add]; exact hz)).comp
    (f:=fun t : H n × H n => t.1+t.2) (x:=(z,w)) hf
  exact h.congr (Eventually.of_forall fun t => congrArg (C.liftChart p)
    (map_add C.projection t.1 t.2))

theorem analytic_neg (p z : H n) (hz : -C.projection z ∈ (C.liftChart p).source) :
    AnalyticAt ℂ (fun x => C.liftChart p (-C.projection x)) z := by
  have h := (read_lift C p (-z) (by rw [map_neg]; exact hz)).comp
    (show AnalyticAt ℂ (fun t : H n => -t) z from analyticAt_id.neg)
  exact h.congr (Eventually.of_forall fun t => congrArg (C.liftChart p)
    (map_neg C.projection t))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
