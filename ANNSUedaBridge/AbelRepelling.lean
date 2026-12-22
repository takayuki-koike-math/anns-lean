module

public import ANNSUedaBridge.AbelFlower

/-! # ANNS III.3.16. Equation (261) on attracting and repelling petals of a rationally neutral germ. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

theorem repelling (p : Parabolic F k a) {U : Set ℂ} (hu : U ∈ 𝓝 (0:ℂ)) :
    ∃ H : Germ, (H.e : ℂ → ℂ) = F ∧ Parabolic H.e.symm k (-a) ∧
      ∀ᶠ R in atTop, Flower F k a U R ∧ Flower H.e.symm k (-a) (U ∩ H.e.target) R := by
  obtain ⟨H,e,h⟩ := p.represented
  exact ⟨H,e,h,(flowers p hu).and (flowers h (inter_mem hu (H.e.open_target.mem_nhds H.target)))⟩

end Fatou

open Fatou

/-- Equation (261) for every nontrivial finite-order-multiplier return,
including the petals of the inverse germ. -/
theorem equation_261 (G : Germ) {q : ℕ} (hr : G.multiplier^q = 1)
    (hw : ¬ (G.e : ℂ → ℂ)^[q] =ᶠ[𝓝 0] id) {U : Set ℂ} (hu : U ∈ 𝓝 (0:ℂ)) :
    ∃ (k : ℕ) (a : ℂ) (H : Germ), Parabolic ((G.e : ℂ → ℂ)^[q]) k a ∧
      (H.e : ℂ → ℂ) = (G.e : ℂ → ℂ)^[q] ∧ Parabolic H.e.symm k (-a) ∧
      ∀ᶠ R in atTop, Flower ((G.e : ℂ → ℂ)^[q]) k a U R ∧
        Flower H.e.symm k (-a) (U ∩ H.e.target) R := by
  obtain ⟨k,a,p⟩ := equation_259 G hr hw
  obtain ⟨H,e,h,t⟩ := repelling p hu
  exact ⟨k,a,H,p,e,h,t⟩

end
end ANNS.ChapterIII.Dynamics
