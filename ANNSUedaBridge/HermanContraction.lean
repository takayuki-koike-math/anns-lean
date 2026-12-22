module

public import ANNSUedaBridge.HermanBall

/-! # ANNS III.3.13. Applying Theorem I.3.8 to a closed ball. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

variable {δ : ℂ} {r : ℝ} {U : Set H} {T : H → H}

/-- Import and apply the ANNS contraction theorem, including actual
convergence of the iterates and uniqueness on the closed invariant set. -/
theorem HalfOn.fixed (h : HalfOn T U) (hc : IsClosed U) (hu : U.Nonempty) :
    ∃ a ∈ U, T a = a ∧ (∀ x ∈ U, T x = x → x = a) ∧
      ∀ x ∈ U, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 a) := by
  let R : U → U := fun y => ⟨T y,h.maps y.property⟩
  have : CompleteSpace U := hc.completeSpace_coe
  have : Nonempty U := hu.to_subtype
  have e : ContractingWith (1/2) R :=
    ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y =>
      h.lip.dist_le_mul _ x.property _ y.property⟩
  obtain ⟨v,ev,w,t⟩ := ANNS.ChapterI.theorem_3_8 R e
  refine ⟨v,v.property,congrArg Subtype.val ev,?_,?_⟩
  · intro x hx ex
    exact congrArg Subtype.val (w ⟨x,hx⟩ (Subtype.ext ex))
  intro x hx
  have m : Semiconj (Subtype.val : U → H) R T := fun _ => rfl
  exact (continuous_subtypeVal.continuousAt.tendsto.comp (t ⟨x,hx⟩)).congr'
    (Eventually.of_forall fun n => m.iterate_right n ⟨x,hx⟩)

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
