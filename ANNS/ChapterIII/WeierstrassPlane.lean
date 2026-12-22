module

public import ANNS.ChapterIII.WeierstrassFan

/-! # A compatible triangulation of an ambient real plane neighborhood

The family may include the empty set, the entire neighborhood, isolated
zeros, singular curves and repeated equations. The neighborhood fits
inside any prescribed neighborhood of the origin.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology Metric ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I : Type} [Finite I] {n : ℕ}
    {f : Space 1 → ℝ} {g : I → Space 1 → ℝ} {U : Set (Base 1)} {W : Set ℝ}
    {a : Base 1 → Fin n → ℂ} {b : I → Fin n → Base 1 → ℂ}

/-- An ambient triangulation preserving all the closed conditions on the hypersurface. -/
theorem RealWindow.ambient (h : RealWindow f g U W a b) :
    ∃ D : Set (Space 1), IsOpen D ∧ 0 ∈ D ∧ D ⊆ U ×ˢ W ∧
      ∃ κ : Type, ∃ T : Triangulation D κ, ∀ {x y : D}, Shared T x y →
        f x.val = 0 → f y.val = 0 ∧ ∀ i, g i x.val = 0 → g i y.val = 0 := by
  obtain ⟨r,hr,hu,ht⟩ := h.punctured
  let A := ball (0 : Base 1) r
  obtain ⟨m,e,he,he0,hep⟩ := h.one_side hr hu ht (s := 1) (Or.inl rfl)
  obtain ⟨l,d,hd,hd0,hdm⟩ := h.one_side hr hu ht (s := -1) (Or.inr rfl)
  let D := A ×ˢ W
  have sub : D ⊆ U ×ˢ W := fun _ hx => ⟨hu hx.1,hx.2⟩
  let j : D → ↥A × ℝ := fun x => (⟨x.val.1,x.property.1⟩,x.val.2)
  have hj : IsOpenEmbedding j :=
    ((Homeomorph.refl ↥A).isOpenEmbedding.prodMap h.interval.isOpenEmbedding_subtypeVal).comp
      (Homeomorph.Set.prod A W).isOpenEmbedding
  have hev := (placed_open (show IsOpen A from isOpen_ball) (e.trans d)).comp hj
  obtain ⟨κ,T,hT⟩ := open_affine_signs (f := wall m l) (b := fun _ => 0)
    (locallyFinite_of_finite _) hev.isOpen_range
  let c := hev.isEmbedding.toHomeomorph
  refine ⟨D,isOpen_ball.prod h.interval,⟨mem_ball_self hr,h.zero⟩,sub,κ,along c T,?_⟩
  intro x y hxy hx
  have hw : SameSigns (wall m l) (fun _ => 0)
      (place (e.trans d) (j x)) (place (e.trans d) (j y)) :=
    hT (x := c x) (y := c y) hxy
  obtain ⟨hy,hij⟩ := fan_pair he hd he0 hd0 hep hdm h.origin hw
    ((h.main _ (sub x.property)).mp hx)
  have hz := (h.main _ (sub y.property)).mpr hy
  exact ⟨hz,fun i hi => (h.aux _ (sub y.property) hz i).mpr
    (hij i ((h.aux _ (sub x.property) hx i).mp hi))⟩

theorem real_plane_germ (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {O : Set (Space 1)} (ho : O ∈ 𝓝 0) :
    ∃ D : Set (Space 1), IsOpen D ∧ 0 ∈ D ∧ D ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation D κ, ∀ i, OnFaces T {x | g i x.val = 0} := by
  obtain ⟨F,hF,hn,hs⟩ := real_union hg
  obtain ⟨L,hL⟩ := real_direction hF hn
  let P := fun i x => g i (L x)
  have hP (i : I) : AnalyticAt ℝ (P i) 0 := (hg i).comp_of_eq (L.analyticAt _) (map_zero L)
  have hF' : AnalyticAt ℝ (F ∘ L) 0 := hF.comp_of_eq (L.analyticAt _) (map_zero L)
  have hc : ∀ᶠ x in 𝓝 0, ∀ i, ContinuousAt (g i) x :=
    eventually_all.mpr fun i => (hg i).eventually_analyticAt.mono fun _ h => h.continuousAt
  have hid : ∀ᶠ x in 𝓝 0, ∀ i, (∀ᶠ z in 𝓝 0, g i z = 0) → g i x = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : ∀ᶠ z in 𝓝 0, g i z = 0
    · exact h.mono fun _ he _ => he
    exact Eventually.of_forall fun _ hi => (h hi).elim
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  obtain ⟨n,a,b,U,W,h,hw⟩ := real_window (f := F ∘ L) hF' hL hP
    (hl (inter_mem ho (inter_mem hs (inter_mem hc hid))))
  obtain ⟨D,hD,hz,hsub,κ,T,ht⟩ := h.ambient
  let V := L.symm ⁻¹' D
  have hV : IsOpen V := hD.preimage L.symm.continuous
  have hv : (0 : Space 1) ∈ V := by change L.symm 0 ∈ D; rwa [map_zero]
  let e : ↥V ≃ₜ ↥D := L.symm.toHomeomorph.subtype fun _ => Iff.rfl
  have eq (x : V) : L (e x).val = x.val := L.apply_symm_apply x.val
  have H (x : V) : x.val ∈ O ∧ (F x.val = 0 ↔ ∃ i, (¬ ∀ᶠ z in 𝓝 0, g i z = 0) ∧ g i x.val = 0) ∧
      (∀ i, ContinuousAt (g i) x.val) ∧ (∀ i, (∀ᶠ z in 𝓝 0, g i z = 0) → g i x.val = 0) := by
    rw [← eq x]
    exact hw (hsub (e x).property)
  refine ⟨V,hV,hv,fun x hx => (H ⟨x,hx⟩).1,κ,along e T,fun i => ⟨?_,?_⟩⟩
  · exact isClosed_eq (continuous_iff_continuousAt.mpr fun x =>
      ((H x).2.2.1 i).comp continuous_subtypeVal.continuousAt) continuous_const
  intro x y hxy hx
  change g i x.val = 0 at hx
  change g i y.val = 0
  by_cases hi : ∀ᶠ z in 𝓝 0, g i z = 0
  · exact (H y).2.2.2 i hi
  have hfx := (H x).2.1.mpr ⟨i,hi,hx⟩
  have step := ht (x := e x) (y := e y) hxy
  simp only [Function.comp_apply,P,eq] at step
  exact (step hfx).2 i hx

end ANNS.ChapterIII.Triangulations.WeierstrassLift
