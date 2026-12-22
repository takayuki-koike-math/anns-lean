module

public import ANNS.ChapterIII.ComplexManifold
public import ANNS.ChapterIII.AtlasDimension
public import ANNS.ChapterI.AdditiveCoveringManifold

/-! # ANNS III.2.138. Translation charts for any additive covering and compatibility under change of coordinates -/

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


def localChart (p : H n) : Chart X := ⟨n,C.liftChart p⟩

theorem transition (f : H n ≃L[ℂ] H m)
    (hf : ∀ z,D.projection (f z) = C.projection z)
    (p : H n) (q : H m) {x : X}
    (h : x ∈ (localChart C p).e.source) (k : x ∈ (localChart D q).e.source) :
    Chart.RegularAt (localChart C p) (localChart D q) id x := by
  let e := (C.liftChart p).symm.trans (D.liftChart q)
  have hp : x ∈ (C.liftChart p).source := h
  have he : C.liftChart p x ∈ e.source :=
    ⟨(C.liftChart p).map_source hp,show (C.liftChart p).symm (C.liftChart p x) ∈
      (D.liftChart q).source by rw [(C.liftChart p).left_inv hp]; exact k⟩
  have b : ∀ z ∈ e.source, C.projection ((f.symm ∘ e) z) = C.projection z := by
    intro z hz
    rw [← hf,Function.comp_apply,f.apply_symm_apply]
    have hy : (C.liftChart p).symm z ∈ (D.liftChart q).source := hz.2
    simpa only [e,OpenPartialHomeomorph.trans_apply,C.liftChart_symm,D.liftChart_symm] using
      (D.liftChart q).left_inv hy
  have v := C.lift_eventually_translation e.open_source (f.symm.continuous.comp_continuousOn
    e.continuousOn) b he
  refine ⟨continuousAt_id,?_⟩
  change AnalyticAt ℂ e (C.liftChart p x)
  have a : AnalyticAt ℂ (f.symm ∘ e) (C.liftChart p x) :=
    (analyticAt_id.add analyticAt_const).congr v.symm
  refine ((f.analyticAt _).comp a).congr ?_
  exact Eventually.of_forall fun z => f.apply_symm_apply (e z)

def atlas : Atlas X where
  chart x := localChart C (C.representative x)
  mem := C.mem_chart_source
  transition _ _ := transition C C (ContinuousLinearEquiv.refl ℂ _) (fun _ => rfl) _ _

theorem pure : (atlas C).Pure n := fun _ => rfl

theorem compatible (f : H n ≃L[ℂ] H m) (hf : ∀ z,D.projection (f z) = C.projection z) :
    (atlas C).Equivalent (atlas D) := by
  refine ⟨fun x => transition C D f hf _ _ ((atlas C).mem x) ((atlas D).mem x),
    fun x => transition D C f.symm ?_ _ _ ((atlas D).mem x) ((atlas C).mem x)⟩
  intro z
  rw [← hf,f.apply_symm_apply]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
