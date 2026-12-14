module

public import ANNS.ChapterI.GreeneGeneric

/-! # Simultaneous detection of tangent directions by 2n+1 components
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable [FiniteDimensional ℝ E] {S : Set H}

theorem generic_tangent [BaireSpace H] (hs : Detects S) (hk : 2*finrank ℝ E < k)
    (a : Fin k → H) {U : Set E} (ho : IsOpen U)
    (φ : E → M) (hφ : ∀ f : H,ContDiffOn ℝ ∞ (f.val ∘ φ) U) :
    ∀ᶠ p in residual (Box (ev H) S k),∀ x ∈ U,∀ v,
      (∃ f : H,fderiv ℝ (f.val ∘ φ) x v ≠ 0) →
      ∃ i,fderiv ℝ ((a i + p.val i).val ∘ φ) x v ≠ 0 := by
  have ht (z : E × E) : ∃ L : H →L[ℝ] ℝ,z.1 ∈ U →
      ∀ f,L f = fderiv ℝ (f.val ∘ φ) z.1 z.2 := by
    by_cases hz : z.1 ∈ U
    · obtain ⟨L,hL⟩ := derivative_functional φ z.1 z.2
        (fun f : H ↦ ((hφ f).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
      exact ⟨L,fun _ ↦ hL⟩
    · exact ⟨0,fun h ↦ (hz h).elim⟩
  choose L hL using ht
  let T : E × E → H →ₗ[ℝ] ℝ := fun z ↦ (L z).toLinearMap
  have hd (f : H) : DifferentiableOn ℝ (fun x ↦ T x f) (U ×ˢ univ) := by
    have hc := (hφ f).fderiv_of_isOpen ho (m := ∞) (by simp)
    exact (((hc.comp contDiff_fst.contDiffOn (s := U ×ˢ univ) (fun _ hz ↦ hz.1)).clm_apply
      contDiff_snd.contDiffOn).differentiableOn (by simp)).congr (fun z hz ↦ hL z hz.1 f)
  have hdim : finrank ℝ (E × E) < k := by rw [finrank_prod,← two_mul]; exact hk
  filter_upwards [generic_test hs hdim a (ho.prod isOpen_univ) T hd (fun x _ ↦ (L x).continuous)]
    with p hp
  rintro x hx v ⟨f,hf⟩
  obtain ⟨i,hi⟩ := hp (x,v) ⟨hx,mem_univ _⟩ ⟨f,by rw [← hL (x,v) hx f] at hf; exact hf⟩
  exact ⟨i,by rw [← hL (x,v) hx]; exact hi⟩

end ANNS.GreeneWu
