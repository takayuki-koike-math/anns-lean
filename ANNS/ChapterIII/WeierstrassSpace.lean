module

public import ANNS.ChapterIII.WeierstrassPlane

/-! # Local triangulation of a real analytic hypersurface in three variables

The two-dimensional base is triangulated with the complex determinant
tests of the finite projection. Restricting the base keeps the entire
vertical window, so the root counts are unchanged in every retained fiber.
The final triangulation is on the zero set, with all prescribed traces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical
open Set Filter Topology ANNS.SimplicialStars

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k n d : ℕ} {I : Type}

/-- Shrinking only the base preserves all equations and the reflection property. -/
theorem RealWindow.restrictBase {f : Space k → ℝ} {g : I → Space k → ℝ}
    {U V : Set (Base k)} {W : Set ℝ} {a : Base k → Fin n → ℂ}
    {b : I → Fin n → Base k → ℂ} (h : RealWindow f g U W a b)
    (hv : IsOpen V) (hz : 0 ∈ V) (hs : V ⊆ U) : RealWindow f g V W a b := by
  have sub : V ×ˢ W ⊆ U ×ˢ W := fun _ hx => ⟨hs hx.1,hx.2⟩
  refine ⟨hv,hz,h.origin,h.interval,h.zero,fun i => (h.coeff i).mono hs,
    fun i j => (h.rest i j).mono hs,fun y hy => h.inside y (hs hy),?_,
    fun x hx => h.main x (sub hx),fun x hx => h.aux x (sub hx)⟩
  intro y z hy
  exact h.reflect ⟨y.val,hs y.property⟩ z hy

variable [Finite I]

/-- Complex-valued real analytic tests on the two-dimensional parameter space. -/
theorem real_plane_tests {G : I → Base 2 → ℂ} (hg : ∀ i, AnalyticAt ℝ (G i) 0)
    {O : Set (Base 2)} (ho : O ∈ 𝓝 0) :
    ∃ V : Set (Base 2), IsOpen V ∧ 0 ∈ V ∧ V ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation V κ, ∀ i, OnFaces T {x | G i x.val = 0} := by
  let L : Space 1 ≃L[ℝ] Base 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Space,Base,Module.finrank_prod])
  let P (i : I) (x : Space 1) := Complex.normSq (G i (L x))
  have hp (i : I) : AnalyticAt ℝ (P i) 0 := by
    have h : AnalyticAt ℝ (G i ∘ L) 0 :=
      (hg i).comp_of_eq (L.analyticAt _) (map_zero L)
    have hr := (Complex.reCLM.analyticAt _).comp h
    have hi := (Complex.imCLM.analyticAt _).comp h
    exact (hr.mul hr).add (hi.mul hi)
  have hL : L ⁻¹' O ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨D,hD,hz,hs,κ,T,ht⟩ := real_plane_germ hp hL
  let V := L.symm ⁻¹' D
  have hv : (0 : Base 2) ∈ V := by change L.symm 0 ∈ D; rwa [map_zero]
  let e : ↥V ≃ₜ ↥D := L.symm.toHomeomorph.subtype fun _ => Iff.rfl
  refine ⟨V,hD.preimage L.symm.continuous,hv,?_,κ,along e T,fun i => ?_⟩
  · intro x hx
    have h : L (L.symm x) ∈ O := hs hx
    rwa [L.apply_symm_apply] at h
  have eq : {x : V | G i x.val = 0} = e ⁻¹' {y | P i y.val = 0} := by
    ext x
    change G i x.val = 0 ↔ Complex.normSq (G i (L (L.symm x.val))) = 0
    rw [L.apply_symm_apply]
    simp
  rw [eq]
  exact (ht i).preimage e

/-- After shrinking the real plane base, one triangulation detects the
multiple-root locus and stratifies all the marked fiber cardinalities. -/
theorem real_plane_strata {U : Set (Base 2)} {a : Base 2 → Fin n → ℂ}
    {b : I → Fin d → Base 2 → ℂ} (hu : U ∈ 𝓝 0)
    (ha : ∀ i, AnalyticOnNhd ℝ (fun t => a t i) U)
    (hb : ∀ i j, AnalyticOnNhd ℝ (b i j) U) :
    ∃ V : Set (Base 2), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∃ κ : Type, ∃ T : Triangulation V κ,
        OnFaces T {y | ((proj (family V a)) ⁻¹' {y}).ncard < n} ∧
        Stratifies (family V a) (marks V b) T := by
  obtain ⟨V,hv,hz,hs,κ,T,ht⟩ := real_plane_tests (G := test a b)
    (fun t => analytic_tests ha hb t 0 (mem_of_mem_nhds hu)) hu
  exact ⟨V,hv,hz,hs,κ,T,reduce_tests ht⟩

variable {f : Space 2 → ℝ} {g : I → Space 2 → ℝ}

/-- Arbitrarily small open neighborhoods with a compatible triangulation
of the real hypersurface itself, including singular and repeated equations. -/
theorem real_space_germ (hf : AnalyticAt ℝ f 0)
    (hn : ¬ ∀ᶠ x in 𝓝 (0 : Space 2), f x = 0) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {O : Set (Space 2)} (ho : O ∈ 𝓝 0) :
    ∃ D : Set (Space 2), IsOpen D ∧ 0 ∈ D ∧ D ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation (realZeros f D) κ, ∀ i, OnFaces T {x | g i x.val = 0} := by
  obtain ⟨L,hL⟩ := real_direction hf hn
  have hF : AnalyticAt ℝ (f ∘ L) 0 := hf.comp_of_eq (L.analyticAt _) (map_zero L)
  have hG (i : I) : AnalyticAt ℝ (g i ∘ L) 0 :=
    (hg i).comp_of_eq (L.analyticAt _) (map_zero L)
  have hl : L ⁻¹' O ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨n,a,b,U,W,h,hs⟩ := real_window (f := f ∘ L) (g := fun i => g i ∘ L) hF hL hG hl
  obtain ⟨V,hv,hz,hsub,_,_,_,ht⟩ :=
    real_plane_strata (h.base.mem_nhds h.center) h.coeff h.rest
  obtain ⟨κ,T,hT⟩ := (h.restrictBase hv hz hsub).traces ht
  let D := L.symm ⁻¹' (V ×ˢ W)
  have hD : IsOpen D := (hv.prod h.interval).preimage L.symm.continuous
  have hd : (0 : Space 2) ∈ D := by
    change L.symm 0 ∈ V ×ˢ W
    rw [map_zero]
    exact ⟨hz,h.zero⟩
  have he : ∀ x, x ∈ realZeros f D ↔ L.symm x ∈ realZeros (f ∘ L) (V ×ˢ W) := by
    intro x
    simp only [realZeros,D,mem_ofPred_eq,mem_preimage,Function.comp_apply,L.apply_symm_apply]
  let e : ↥(realZeros f D) ≃ₜ ↥(realZeros (f ∘ L) (V ×ˢ W)) :=
    L.symm.toHomeomorph.subtype he
  refine ⟨D,hD,hd,?_,κ,along e T,fun i => ?_⟩
  · intro x hx
    change L.symm x ∈ V ×ˢ W at hx
    have hx' : L (L.symm x) ∈ O := hs (a := L.symm x) ⟨hsub hx.1,hx.2⟩
    rwa [L.apply_symm_apply] at hx'
  have eq : {x : realZeros f D | g i x.val = 0} = e ⁻¹' {y | (g i ∘ L) y.val = 0} := by
    ext x
    change g i x.val = 0 ↔ g i (L (L.symm x.val)) = 0
    rw [L.apply_symm_apply]
  rw [eq]
  exact (hT i).preimage e

end ANNS.ChapterIII.Triangulations.WeierstrassLift
