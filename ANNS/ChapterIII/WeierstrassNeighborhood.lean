module

public import ANNS.ChapterIII.WeierstrassStrata
public import ANNS.ChapterIII.WeierstrassLocalEquations
public import ANNS.ChapterIII.WeierstrassBox
public import ANNS.ChapterIII.FiniteProductCells

/-! # Local complex Weierstrass models with simultaneous compatible cuts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open ANNS.RootContinuity ANNS.SimplicialStars Set Filter Topology
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I V : Type} {n : ℕ} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- All roots are inside the chosen window. Thus the boundary in the vertical
direction does not truncate any of the fibers used to count points. -/
structure Window (f : V × ℂ → ℂ) (g : I → V × ℂ → ℂ) (U : Set V) (W : Set ℂ)
    (a : V → Fin n → ℂ) (b : I → Fin n → V → ℂ) : Prop where
  base : IsOpen U
  center : 0 ∈ U
  disk : IsOpen W
  zero : 0 ∈ W
  coeff : ∀ i, AnalyticOnNhd ℂ (fun y => a y i) U
  rest : ∀ i j, AnalyticOnNhd ℂ (b i j) U
  inside : ∀ y ∈ U, ∀ z, (coefficientPolynomial (a y)).val.eval z = 0 → z ∈ W
  main : ∀ x ∈ U ×ˢ W, f x = 0 ↔ (coefficientPolynomial (a x.1)).val.eval x.2 = 0
  aux : ∀ x ∈ U ×ˢ W, f x = 0 → ∀ i, g i x = 0 ↔ cutValue b i x.1 x.2 = 0

variable {f : V × ℂ → ℂ} {g : I → V × ℂ → ℂ} {U : Set V} {W : Set ℂ}
    {a : V → Fin n → ℂ} {b : I → Fin n → V → ℂ}

theorem choose_window [Finite I] (ha : ∀ j, AnalyticAt ℂ (fun y => a y j) 0) (h0 : a 0 = 0)
    (hb : ∀ i j, AnalyticAt ℂ (b i j) 0)
    (he : ∀ᶠ x in 𝓝 (0 : V × ℂ), (f x = 0 ↔ (coefficientPolynomial (a x.1)).val.eval x.2 = 0) ∧
      (f x = 0 → ∀ i, g i x = 0 ↔ ∑ j : Fin n, b i j x.1 * x.2 ^ j.val = 0))
    {S : Set (V × ℂ)} (hs : S ∈ 𝓝 0) :
    ∃ U W, Window f g U W a b ∧ U ×ˢ W ⊆ S := by
  have hp : Tendsto Prod.fst (𝓝 (0 : V × ℂ)) (𝓝 (0 : V)) := continuous_fst.continuousAt
  have h1 := hp.eventually (eventually_all.mpr (fun j => (ha j).eventually_analyticAt))
  have h2 := hp.eventually (eventually_all.mpr (fun i =>
    eventually_all.mpr (fun j => (hb i j).eventually_analyticAt)))
  obtain ⟨A,B,ho,hc,hw,hz,hd,hi⟩ := small_box
    (continuousAt_pi.mpr fun j => (ha j).continuousAt) h0
    (inter_mem hs (inter_mem he (inter_mem h1 h2)))
  refine ⟨A,B,⟨ho,hc,hw,hz,?_,?_,hi,fun x hx => (hd hx).2.1.1,
    fun x hx => (hd hx).2.1.2⟩,fun _ hx => (hd hx).1⟩
  · exact fun i y hy => (hd (a := (y,0)) ⟨hy,hz⟩).2.2.1 i
  · exact fun i j y hy => (hd (a := (y,0)) ⟨hy,hz⟩).2.2.2 i j

def zeros {E : Type} (f : E → ℂ) (D : Set E) : Set E := {x | x ∈ D ∧ f x = 0}

def Window.chart (h : Window f g U W a b) :
    ↥(zeros f (U ×ˢ W)) ≃ₜ ↥(locus (family U a)) where
  toFun x := ⟨(⟨x.val.1,x.property.1.1⟩,x.val.2),(h.main _ x.property.1).mp x.property.2⟩
  invFun x :=
    let hx : (x.val.1.val,x.val.2) ∈ U ×ˢ W :=
      ⟨x.val.1.property,h.inside x.val.1.val x.val.1.property _ x.property⟩
    ⟨(x.val.1.val,x.val.2),hx,(h.main _ hx).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun :=
    ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

theorem Window.traces (h : Window f g U W a b)
    {ι : Type} {T : Triangulation U ι} (ht : Stratifies (family U a) (marks U b) T) :
    ∃ κ : Type, ∃ R : Triangulation (zeros f (U ×ˢ W)) κ,
      ∀ i, OnFaces R {x | g i x.val = 0} := by
  obtain ⟨κ,R,hr⟩ := lift_domain h.coeff h.rest ht
  refine ⟨κ,along h.chart R,fun i => ?_⟩
  have eq : {x : zeros f (U ×ˢ W) | g i x.val = 0} =
      h.chart ⁻¹' cut (family U a) (marks U b) i :=
    Set.ext (fun x => h.aux _ x.property.1 x.property.2 i)
  rw [eq]
  exact ⟨(hr i).closed.preimage h.chart.continuous,fun {x y} hx =>
    (hr i).shared (x := h.chart x) (y := h.chart y) hx⟩

/-- Arbitrarily small neighborhoods of a complex plane hypersurface germ.
Here the triangulation is on the hypersurface itself. -/
theorem plane_germ [Finite I] {f : ℂ × ℂ → ℂ} {g : I → ℂ × ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hn : ¬ ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), f x = 0)
    (hg : ∀ i, AnalyticAt ℂ (g i) 0) {O : Set (ℂ × ℂ)} (ho : O ∈ 𝓝 0) :
    ∃ D : Set (ℂ × ℂ), IsOpen D ∧ 0 ∈ D ∧ D ⊆ O ∧
      ∃ κ : Type, ∃ R : Triangulation (zeros f D) κ, ∀ i, OnFaces R {x | g i x.val = 0} := by
  obtain ⟨L,n,a,b,ha,h0,hb,he⟩ := linear_equations hf hn hg
  have hL : L ⁻¹' O ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨U,W,h,hs⟩ := choose_window (f := f ∘ L) (g := fun i => g i ∘ L) ha h0 hb he hL
  obtain ⟨ι,T,_,ht⟩ := complex_strata h.base h.coeff h.rest
  obtain ⟨κ,R,hr⟩ := h.traces ht
  let D := L.symm ⁻¹' (U ×ˢ W)
  have hD : IsOpen D := (h.base.prod h.disk).preimage L.symm.continuous
  have hz : (0 : ℂ × ℂ) ∈ D := by
    change L.symm 0 ∈ U ×ˢ W
    rw [map_zero]
    exact ⟨h.center,h.zero⟩
  have heq : ∀ x, x ∈ zeros f D ↔ L.symm x ∈ zeros (f ∘ L) (U ×ˢ W) := by
    intro x
    simp only [zeros,D,mem_ofPred_eq,mem_preimage,Function.comp_apply,L.apply_symm_apply]
  let e : ↥(zeros f D) ≃ₜ ↥(zeros (f ∘ L) (U ×ˢ W)) :=
    L.symm.toHomeomorph.subtype heq
  refine ⟨D,hD,hz,?_,κ,along e R,fun i => ?_⟩
  · intro x hx
    have hx' : L (L.symm x) ∈ O := hs hx
    rwa [L.apply_symm_apply] at hx'
  have eq : {x : zeros f D | g i x.val = 0} = e ⁻¹' {y | (g i ∘ L) y.val = 0} := by
    ext x
    change g i x.val = 0 ↔ g i (L (L.symm x.val)) = 0
    rw [L.apply_symm_apply]
  rw [eq]
  exact ⟨(hr i).closed.preimage e.continuous,fun {x y} hx =>
    (hr i).shared (x := e x) (y := e y) hx⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
