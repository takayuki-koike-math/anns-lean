module

public import ANNS.ChapterIII.WeierstrassStack
public import ANNS.ChapterIII.WeierstrassSpace

/-! # Dimension induction for simultaneous local real analytic triangulation

The induction hypothesis concerns only the base of the projection. The
weighted tests detect membership on each sheet. The additional pair tests
keep the heights of all complex roots ordered through collisions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I : Type} {k n : ℕ}

def LocalAtZero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (J : Type) [Finite J] (F : J → E → ℝ), (∀ i, AnalyticAt ℝ (F i) 0) →
    ∀ O ∈ 𝓝 (0 : E), ∃ D : Set E, IsOpen D ∧ 0 ∈ D ∧ D ⊆ O ∧
      ∃ κ : Type, ∃ R : Triangulation D κ, ∀ i, OnFaces R {x | F i x.val = 0}

theorem LocalAtZero.complex_tests (ih : LocalAtZero (Base k)) [Finite I]
    {G : I → Base k → ℂ} (hg : ∀ i, AnalyticAt ℝ (G i) 0) {O : Set (Base k)} (ho : O ∈ 𝓝 0) :
    ∃ V : Set (Base k), IsOpen V ∧ 0 ∈ V ∧ V ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation V κ, ∀ i, OnFaces T {x | G i x.val = 0} := by
  let P (i : I) (x : Base k) := Complex.normSq (G i x)
  have hp (i : I) : AnalyticAt ℝ (P i) 0 := by
    have hr := (Complex.reCLM.analyticAt _).comp (hg i)
    have hi := (Complex.imCLM.analyticAt _).comp (hg i)
    exact (hr.mul hr).add (hi.mul hi)
  obtain ⟨D,hD,hz,hs,κ,T,ht⟩ := ih I P hp _ ho
  refine ⟨D,hD,hz,hs,κ,T,fun i => ?_⟩
  simpa only [P,Complex.normSq_eq_zero] using ht i

variable {f : Space k → ℝ} {g : I → Space k → ℝ} {U : Set (Base k)} {W : Set ℝ}
    {a : Base k → Fin n → ℂ} {b : I → Fin n → Base k → ℂ}

theorem RealWindow.stratify [Finite I] (h : RealWindow f g U W a b)
    (ih : LocalAtZero (Base k)) :
    ∃ V : Set (Base k), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∃ κ : Type, ∃ T : Triangulation V κ,
        OnFaces T {y | ((proj (family V a)) ⁻¹' {y}).ncard < n} ∧
        HeightData (family V a) (marks V b) T := by
  let F := Sum.elim (test a b) (pairTest a)
  have hf : ∀ t, AnalyticAt ℝ (F t) 0 := by
    rintro (t | t)
    · exact analytic_tests h.coeff h.rest t 0 h.center
    exact analytic_pairTest (fun i => h.coeff i 0 h.center) t
  obtain ⟨V,hv,hz,hs,κ,T,ht⟩ := ih.complex_tests hf (h.base.mem_nhds h.center)
  obtain ⟨h0,hc⟩ := reduce_tests (T := T) (a := a) (b := b) (fun t => ht (.inl t))
  have h' := h.restrictBase hv hz hs
  have ha : Continuous (family V a) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
      (h'.coeff i y.val y.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have hb : ∀ i j, Continuous (marks V b i j) :=
    fun i j => continuous_iff_continuousAt.mpr fun y =>
      (h'.rest i j y.val y.property).continuousAt.comp continuous_subtypeVal.continuousAt
  exact ⟨V,hv,hz,hs,κ,T,h0,height_data ha hb h'.reflect hc (fun t => ht (.inr t))⟩

theorem RealWindow.cylinder [Finite I] (h : RealWindow f g U W a b)
    (ih : LocalAtZero (Base k)) :
    ∃ D : Set (Space k), IsOpen D ∧ 0 ∈ D ∧ D ⊆ U ×ˢ W ∧
      ∃ κ : Type, ∃ T : Triangulation D κ, ∀ {x y : D}, Shared T x y →
        f x.val = 0 → f y.val = 0 ∧ ∀ i, g i x.val = 0 → g i y.val = 0 := by
  obtain ⟨V,hv,hz,hs,ι,T,_,hd⟩ := h.stratify ih
  have ha : Continuous (family V a) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
      (h.coeff i _ (hs y.property)).continuousAt.comp continuous_subtypeVal.continuousAt
  obtain ⟨A,hA,h0,sub,κ,R,hr⟩ := stack_near hv T (height_continuous ha)
    (fun y => heights_monotone _) hd.collisions ⟨0,hz⟩ h.interval
  have hsub : A ×ˢ W ⊆ U ×ˢ W := fun _ hx => ⟨hs (sub hx.1),hx.2⟩
  refine ⟨_,hA.prod h.interval,⟨h0,h.zero⟩,hsub,κ,R,?_⟩
  intro x y hxy hx
  let p : V := ⟨x.val.1,sub x.property.1⟩
  let q : V := ⟨y.val.1,sub y.property.1⟩
  have hroot : (p,(x.val.2 : ℂ)) ∈ locus (family V a) := (h.main _ (hsub x.property)).mp hx
  obtain ⟨i,hi⟩ := height_at_root hroot
  change x.val.2 = height (family V a) i p at hi
  obtain ⟨hpq,he⟩ := hr hxy
  have hi' : y.val.2 = height (family V a) i q := he i hi
  have hm : (q,(y.val.2 : ℂ)) ∈ locus (family V a) := by
    rw [hi']
    rw [hi] at hroot
    exact (hd.onRoot i).shared hpq hroot
  have hy := (h.main _ (hsub y.property)).mpr hm
  refine ⟨hy,fun j hj => (h.aux _ (hsub y.property) hy j).mpr ?_⟩
  have hxj : cutValue (marks V b) j p (x.val.2 : ℂ) = 0 :=
    (h.aux _ (hsub x.property) hx j).mp hj
  rw [hi] at hroot hxj
  have hq := (hd.onCut i j).shared hpq ⟨hroot,hxj⟩
  rw [hi']
  exact hq.2

theorem local_step [Finite I] (ih : LocalAtZero (Base k)) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {O : Set (Space k)} (ho : O ∈ 𝓝 0) :
    ∃ D : Set (Space k), IsOpen D ∧ 0 ∈ D ∧ D ⊆ O ∧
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
  obtain ⟨D,hD,hz,hsub,κ,T,ht⟩ := h.cylinder ih
  let V := L.symm ⁻¹' D
  have hV : IsOpen V := hD.preimage L.symm.continuous
  have hv : (0 : Space k) ∈ V := by change L.symm 0 ∈ D; rwa [map_zero]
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

theorem LocalAtZero.transfer {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : LocalAtZero E) (L : E ≃L[ℝ] F) :
    LocalAtZero F := by
  intro J _ G hg O ho
  let P := fun j => G j ∘ L
  have hp (j : J) : AnalyticAt ℝ (P j) 0 :=
    (hg j).comp_of_eq (L.analyticAt _) (map_zero L)
  have hl : L ⁻¹' O ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨D,hD,hz,hs,κ,T,ht⟩ := h _ _ hp _ hl
  let V := L.symm ⁻¹' D
  have hv : (0 : F) ∈ V := by change L.symm 0 ∈ D; rwa [map_zero]
  let e : ↥V ≃ₜ ↥D := L.symm.toHomeomorph.subtype fun _ => Iff.rfl
  refine ⟨V,hD.preimage L.symm.continuous,hv,?_,κ,along e T,fun j => ?_⟩
  · intro x hx
    have he : L (L.symm x) ∈ O := hs hx
    rwa [L.apply_symm_apply] at he
  have eq : {x : V | G j x.val = 0} = e ⁻¹' {y | P j y.val = 0} := by
    ext x
    change G j x.val = 0 ↔ G j (L (L.symm x.val)) = 0
    rw [L.apply_symm_apply]
  rw [eq]
  exact (ht j).preimage e

theorem all_dimensions (k : ℕ) : LocalAtZero (Base k) := by
  induction k with
  | zero =>
    intro J _ G hg O ho
    obtain ⟨D,hd,hD,hz⟩ := mem_nhds_iff.mp ho
    obtain ⟨κ,⟨T⟩⟩ := normed_open hD
    refine ⟨D,hD,hz,hd,κ,T,fun j => ⟨?_,?_⟩⟩
    · exact Set.Subsingleton.isClosed fun x _ y _ => Subsingleton.elim x y
    intro x y _
    rw [Subsingleton.elim x y]
    exact id
  | succ k ih =>
    have h : LocalAtZero (Space k) := fun _ _ _ hg _ ho => local_step ih hg ho
    exact h.transfer (ContinuousLinearEquiv.ofFinrankEq (by
      simp [Space,Base,Module.finrank_prod]))

theorem finite_dimensional (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : LocalAtZero E :=
  (all_dimensions (Module.finrank ℝ E)).transfer
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Base]))

end ANNS.ChapterIII.Triangulations.WeierstrassLift
