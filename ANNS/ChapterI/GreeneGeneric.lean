module

public import ANNS.ChapterI.GreeneJoint
public import ANNS.ChapterI.GreeneSlope

/-! # Simultaneous preservation of all nonzero tests in a smooth family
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

theorem generic_test [BaireSpace H] (hs : Detects S) (hk : finrank ℝ E < k)
    (a : Fin k → H) {U : Set E} (ho : IsOpen U)
    (T : E → H →ₗ[ℝ] ℝ) (ht : ∀ h,DifferentiableOn ℝ (fun x ↦ T x h) U)
    (hc : ∀ x ∈ U,Continuous (T x)) :
    ∀ᶠ p in residual (Box (ev H) S k),∀ x ∈ U,(∃ h,T x h ≠ 0) →
      ∃ i,T x (a i + p.val i) ≠ 0 := by
  let V := {x ∈ U | ∃ h,T x h ≠ 0}
  have hv : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,h,hh⟩
    filter_upwards [ho.mem_nhds hx,
      ((ht h).continuousOn.continuousAt (ho.mem_nhds hx)).eventually_ne hh] with y hy hy'
    exact ⟨hy,h,hy'⟩
  have hvu : V ⊆ U := fun _ hx ↦ hx.1
  have hh (x) (hx : x ∈ V) : ∃ h,Allowed (Box (ev H) S k) h ∧ T x h ≠ 0 := by
    obtain ⟨h,hm,he⟩ := hs _ (hc _ hx.1) hx.2
    exact ⟨h,allowed_box _ _ hm,he⟩
  have hr := residual_good hk a hv (fun f ↦ (ht f).mono hvu)
    (joint_on_open (T := T) hv (fun f ↦ (ht f).continuousOn.mono hvu)
      (fun _ hx ↦ hc _ hx.1)) hh
  exact mem_of_superset hr (fun _ hp x hx he ↦ hp x ⟨hx,he⟩)

theorem generic_pair [BaireSpace H] (hs : Detects S) (hk : 2*finrank ℝ E < k)
    (a : Fin k → H) {U V : Set E} (ho : IsOpen U) (hv : IsOpen V)
    (φ ψ : E → M) (hφ : ∀ f : H,ContDiffOn ℝ ∞ (f.val ∘ φ) U)
    (hψ : ∀ f : H,ContDiffOn ℝ ∞ (f.val ∘ ψ) V) :
    ∀ᶠ p in residual (Box (ev H) S k),∀ x ∈ U,∀ y ∈ V,
      (∃ f : H,f.val (φ x) ≠ f.val (ψ y)) →
      ∃ i,(a i + p.val i).val (φ x) ≠ (a i + p.val i).val (ψ y) := by
  let T : E × E → H →ₗ[ℝ] ℝ := fun z ↦ ev H (φ z.1) - ev H (ψ z.2)
  have hdim : finrank ℝ (E × E) < k := by rw [finrank_prod,← two_mul]; exact hk
  have hd (f : H) : DifferentiableOn ℝ (fun x ↦ T x f) (U ×ˢ V) :=
    (((hφ f).comp (contDiff_fst.contDiffOn (s := U ×ˢ V)) (fun _ hz ↦ hz.1)).sub
      ((hψ f).comp (contDiff_snd.contDiffOn (s := U ×ˢ V)) (fun _ hz ↦ hz.2))).differentiableOn (by simp)
  have hc (x) (_ : x ∈ U ×ˢ V) : Continuous (T x) :=
    (ev_continuous _ _).sub (ev_continuous _ _)
  filter_upwards [generic_test hs hdim a (ho.prod hv) T hd hc] with p hp
  rintro x hx y hy ⟨f,hf⟩
  obtain ⟨i,hi⟩ := hp (x,y) ⟨hx,hy⟩ ⟨f,sub_ne_zero.mpr hf⟩
  exact ⟨i,sub_ne_zero.mp hi⟩

end ANNS.GreeneWu
