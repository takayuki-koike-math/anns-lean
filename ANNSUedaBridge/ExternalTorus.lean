module

public import ANNSUedaBridge.ExternalOpen

/-! # ANNS III.3.11. Uniform control at all rotations using compactness. -/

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
namespace CircleKAM
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

def circularCore (P : ℂ → Prop) := {z : ℂ | ∀ a : Circle, P (a*z)}

theorem circularCore_mem {P : ℂ → Prop} (p : ∀ z : Circle, ∀ᶠ w in 𝓝 (z:ℂ), P w)
    (z : Circle) : circularCore P ∈ 𝓝 (z:ℂ) := by
  let S := interior {w : ℂ × Circle | P (w.2*w.1)}
  have sub : ({(z:ℂ)} : Set ℂ) ×ˢ (univ : Set Circle) ⊆ S := by
    rintro ⟨y,a⟩ ⟨h,_⟩
    change y = (z:ℂ) at h
    subst y
    have c : Continuous (fun w : ℂ × Circle => (w.2:ℂ) * w.1) :=
      ((show Continuous (fun u : Circle => (u:ℂ)) from continuous_subtypeVal).comp
        continuous_snd).mul continuous_fst
    exact mem_interior_iff_mem_nhds.mpr ((c.tendsto ((z:ℂ),a)).eventually (p (a*z)))
  obtain ⟨V,W,hV,_,hv,hw,ht⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior sub
  apply mem_of_superset (hV.mem_nhds (hv (mem_singleton (z:ℂ))))
  intro y hy a
  exact (show (y,a) ∈ {w : ℂ × Circle | P (w.2*w.1)} from interior_subset (ht (show (y,a) ∈ V ×ˢ W from ⟨hy,hw (mem_univ _)⟩)))

theorem circularCore_mul {P : ℂ → Prop} (a : Circle) (p : z ∈ circularCore P) :
    (a:ℂ)*z ∈ circularCore P := by
  intro b
  rw [← mul_assoc]
  exact p (b*a)

theorem circularCore_self {P : ℂ → Prop} (p : z ∈ circularCore P) : P z := by
  simpa using p 1

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
