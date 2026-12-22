module

public import ANNSUedaBridge.KernelLinear

/-! # ANNS IV.3.4. The canonical identification of two quotient coordinates -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Quotients
variable {G J W : Type} [AddCommGroup G] [Module ℂ G] [AddCommGroup J] [Module ℂ J]
  [AddCommGroup W] [Module ℂ W]
  (q : G →ₗ[ℂ] J) (r : G →ₗ[ℂ] W) (hq : Surjective q) (hr : Surjective r)
  (e : ∀ x,q x = 0 ↔ r x = 0)

include e in
theorem same : q.ker = r.ker :=
  Submodule.ext fun x => e x

def identify (hq : Surjective q) (hr : Surjective r)
    (e : ∀ x,q x = 0 ↔ r x = 0) : J ≃ₗ[ℂ] W :=
  (q.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ (same q r e)).trans (r.quotKerEquivOfSurjective hr))

theorem identify_apply (x : G) : identify q r hq hr e (q x) = r x := by
  change r.quotKerEquivOfSurjective hr (Submodule.quotEquivOfEq _ _ (same q r e)
    ((q.quotKerEquivOfSurjective hq).symm (q x))) = _
  rw [← LinearMap.quotKerEquivOfSurjective_apply_mk q hq x,
    LinearEquiv.symm_apply_apply]
  rfl

end Quotients
end
end ANNS.ChapterIV.JetTopology
