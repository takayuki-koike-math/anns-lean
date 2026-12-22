module

public import ANNS.ChapterIII.SerreSeparation

/-! # ANNS III.2.132. The strong-topology upgrade is isolated from the algebraic comparison -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology Function Set

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]

def IsTVSIso (f : V →ₗ[ℂ] W) : Prop := ∃ e : V ≃L[ℂ] W, ⇑f = e

theorem tvs_iff (f : V →ₗ[ℂ] W) (hc : Continuous f)
    (ho : Bijective f → IsOpenMap f) :
    IsTVSIso f ↔ Bijective f := by
  constructor
  · rintro ⟨e,he⟩
    rw [he]
    exact e.bijective
  · intro hb
    let e := LinearEquiv.ofBijective f hb
    let d := e.toEquiv.toHomeomorphOfContinuousOpen hc (ho hb)
    exact ⟨⟨e,hc,d.symm.continuous⟩,rfl⟩

end ANNS.ChapterIII.DolbeaultQuotient
