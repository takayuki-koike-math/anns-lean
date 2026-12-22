module

public import ANNS.ChapterIII.WeierstrassTrackedVertical

/-! # Induction preserving the finite-coordinate presentations -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tracked_transfer [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {D : Set E} {ι : Type} {T : Triangulation D ι} (ht : Tracked T Subtype.val)
    {e : E ≃ₜ F} (ha : ∀ x, AnalyticAt ℝ e x) :
    Tracked (along (e.symm.subtype (p := fun y => y ∈ e.symm ⁻¹' D)
      (q := fun y => y ∈ D) (fun _ => Iff.rfl)) T) Subtype.val := by
  intro A G _ _ _ _ _ d p hp hd i
  let l : ↥(e.symm ⁻¹' D) ≃ₜ ↥D := e.symm.subtype fun _ => Iff.rfl
  have hc := l.continuous.comp hp
  have hm : Known d (fun y => (l (p y)).val) := by
    refine hd.graph (continuous_subtypeVal.comp hc) (L := fun z x => e x = z) ?_ ?_
    · intro x z
      exact e.toEquiv.eq_symm_apply.symm
    intro x
    let r := ((p x).val,(l (p x)).val)
    exact equal_rule ((ha _).comp ((ContinuousLinearMap.snd ℝ F E).analyticAt r))
      ((ContinuousLinearMap.fst ℝ F E).analyticAt r)
  exact ht A G d (l ∘ p) hc hm i

theorem Build.transfer [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Build E)
    (e : E ≃L[ℝ] F) : Build F := by
  intro K hk R hr
  obtain ⟨D,hs,ι,T,ht,hu⟩ := h (e.symm '' K) (hk.image e.symm.continuous)
    (fun x y => R (e x) (e y)) (fun x hx => Rule.comp (e.analyticAt x) (hr _ (by
      obtain ⟨y,hy,rfl⟩ := hx
      rwa [e.apply_symm_apply])))
  let A := e.symm ⁻¹' D
  let j : ↥A ≃ₜ ↥D := e.symm.toHomeomorph.subtype fun _ => Iff.rfl
  refine ⟨A,fun x hx => hs ⟨_,hx,rfl⟩,ι,along j T,
    tracked_transfer (e := e.toHomeomorph) ht (fun x => e.analyticAt x),?_⟩
  intro x y hxy
  have a : R (e (e.symm x.val)) (e (e.symm y.val)) := hu (x := j x) (y := j y) hxy
  rwa [e.apply_symm_apply,e.apply_symm_apply] at a

variable {k : ℕ} {R : Space k → Space k → Prop}

theorem analytic_regularize {K : Set (Space k)} (hk : IsCompact K) (h : ∀ x ∈ K, Rule x R) :
    ∃ e : Space k ≃ₜ Space k, (∀ x, AnalyticAt ℝ e x) ∧ ∀ x, e x ∈ K → VerticalRule x (fun y z => R (e y) (e z)) := by
  choose J t g r hr hg hz he using fun x : K => (h _ x.property).box
  obtain ⟨A,hA⟩ := hk.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr _)⟩)
  let _ := t
  let I := Σ x : ↥A, {j : J x.val // ¬ ∀ᶠ q in 𝓝 x.val.val, g x.val j q = 0}
  let p := fun i : I => i.1.val.val
  let ρ := fun i : I => r i.1.val
  let F := fun i : I => g i.1.val i.2.val
  obtain ⟨e,ha,hv⟩ := common_shear (r := ρ) (p := p) (F := F)
    (fun _ => hr _) (fun _ => hg _ _) (fun i => i.2.property)
  refine ⟨e,ha,?_⟩
  intro x hx
  obtain ⟨u,hu,hm⟩ := mem_iUnion₂.mp (hA hx)
  let U := ball u.val (r u)
  have hU : e ⁻¹' U ∈ 𝓝 x := e.continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds hm)
  have hs : U ⊆ ball u.val (4*r u) := ball_subset_ball (by linarith [hr u])
  refine ⟨J u,t u,fun j => g u j ∘ e,e ⁻¹' U,?_,hU,fun _ hy _ hy' => he u _ hy _ hy'⟩
  intro j
  refine ⟨(hg u j _ (hs hm)).comp (ha x),?_⟩
  by_cases h0 : ∀ᶠ q in 𝓝 u.val, g u j q = 0
  · exact Or.inl (Eventually.mono hU fun _ hq => hz u j h0 _ (hs hq))
  exact Or.inr (hv ⟨⟨u,hu⟩,⟨j,h0⟩⟩ x hm)


theorem build_step (ih : Build (Base k)) : Build (Space k) := by
  intro L hl P hp
  obtain ⟨e,ha,he⟩ := analytic_regularize hl hp
  have hc : IsCompact (e ⁻¹' L) := e.isProperMap.isCompact_preimage hl
  obtain ⟨D,hs,ι,T,ht,hu⟩ := tracked_vertical (R := fun x y => P (e x) (e y)) ih hc he
  let V := e.symm ⁻¹' D
  let f : ↥V ≃ₜ ↥D := e.symm.subtype fun _ => Iff.rfl
  refine ⟨V,?_,ι,along f T,tracked_transfer (e := e) ht ha,?_⟩
  · intro y hy
    exact hs (show e (e.symm y) ∈ L by rwa [e.apply_symm_apply])
  intro x y hxy
  have h' : P (e (e.symm x.val)) (e (e.symm y.val)) := hu (x := f x) (y := f y) hxy
  rwa [e.apply_symm_apply,e.apply_symm_apply] at h'

theorem build_base (k : ℕ) : Build (Base k) := by
  induction k with
  | zero =>
    intro K _ R hr
    have ho : IsOpen K := isOpen_discrete _
    obtain ⟨κ,⟨T⟩⟩ := normed_open ho
    refine ⟨K,subset_rfl,κ,T,?_,?_⟩
    · intro D G _ _ _ _ _ d p _ hd i
      rcases isEmpty_or_nonempty D with h|h
      · rw [show (fun y => (T.homeomorph (p y)).val i) = fun _ => 0 from funext isEmptyElim]
        exact hd.const _
      obtain ⟨x⟩ := h
      rw [show (fun y => (T.homeomorph (p y)).val i) = fun _ => (T.homeomorph (p x)).val i from
        funext fun y => by rw [Subsingleton.elim (p y) (p x)]]
      exact hd.const _
    intro x y _
    obtain ⟨J,t,f,D,_,hD,he⟩ := hr x.val x.property
    rw [Subsingleton.elim y x]
    exact he _ (mem_of_mem_nhds hD) _ (mem_of_mem_nhds hD) fun _ => ⟨Iff.rfl,Iff.rfl⟩
  | succ k ih =>
    exact (build_step ih).transfer (ContinuousLinearEquiv.ofFinrankEq (by
      simp [Space,Base,Module.finrank_prod]))

theorem build (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Build E :=
  (build_base (Module.finrank ℝ E)).transfer
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Base]))

end ANNS.ChapterIII.Triangulations.WeierstrassLift
