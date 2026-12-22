module

public import ANNSUedaBridge.FatouOrbit

/-! # ANNS III.3.16. Transport from the half-plane to an attracting petal. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {F G f g : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

namespace Chart

variable (C : Chart R φ Z) (v : Advances T R)
    (u : ∀ z ∈ Half R, F (φ z) = φ (T z))
include C v u

theorem petal (h : AnalyticOnNhd ℂ F (φ '' Half R)) : Petal F (φ '' Half R) := by
  refine ⟨C.opened,C.connected,C.boundary,h,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨T z,v.maps hz,(u z hz).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  have t : ∀ n : ℕ, F^[n] (φ z) = φ (T^[n] z) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,u _ (v.maps.iterate n hz)]
  exact (C.tends.comp (v.tends hz)).congr' (Eventually.of_forall fun n => (t n).symm)

theorem abel (h : Coordinate T (Half R) Φ) :
    Coordinate F (φ '' Half R) (Φ ∘ Z) := by
  have y : MapsTo Z (φ '' Half R) (Half R) := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [C.left z hz]
  refine ⟨?_,h.inj.comp C.inverse_inj y,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (h.hol _ (y ⟨_,hz,rfl⟩)).comp (C.inverse _ hz)
  rintro _ ⟨z,hz,rfl⟩
  rw [comp_apply,u z hz,C.left _ (v.maps hz),h.step _ hz,comp_apply,C.left z hz]

end Chart
end Fatou
end
end ANNS.ChapterIII.Dynamics
