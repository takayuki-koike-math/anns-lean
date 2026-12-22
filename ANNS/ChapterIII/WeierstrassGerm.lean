module

public import ANNS.ChapterIII.WeierstrassBranch
public import ANNS.ChapterIII.WeierstrassNeighborhood

/-! # Returning from the polynomial model to the actual analytic projection

The branch values here concern the projection of the original zero set,
in linearly changed coordinates. No continuous ordering of complex roots
is chosen on the base.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Set Function Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I V : Type} {n : ℕ} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V × ℂ → ℂ} {g : I → V × ℂ → ℂ} {U : Set V} {W : Set ℂ}
    {a : V → Fin n → ℂ} {b : I → Fin n → V → ℂ}

/-- Projection in the chosen linear coordinates, with the original equation. -/
def projection (f : V × ℂ → ℂ) (U : Set V) (W : Set ℂ) (x : zeros f (U ×ˢ W)) : U :=
  ⟨x.val.1,x.property.1.1⟩

structure Projected (f : V × ℂ → ℂ) (g : I → V × ℂ → ℂ) (U : Set V) (W : Set ℂ)
    {ι : Type} (T : Triangulation U ι) : Prop where
  properMap : IsProperMap (projection f U W)
  openMap : IsOpenMap (projection f U W)
  finiteFibers : ∀ y, ((projection f U W) ⁻¹' {y}).Finite
  branch : OnFaces T (branchValues (projection f U W))
  total : ∀ {y z}, Shared T y z →
    ((projection f U W) ⁻¹' {y}).ncard = ((projection f U W) ⁻¹' {z}).ncard
  marked : ∀ i, ∀ {y z}, Shared T y z →
    ({x | g i x.val = 0} ∩ (projection f U W) ⁻¹' {y}).ncard =
      ({x | g i x.val = 0} ∩ (projection f U W) ⁻¹' {z}).ncard
  lifted : ∃ κ : Type, ∃ R : Triangulation (zeros f (U ×ˢ W)) κ,
    ∀ i, OnFaces R {x | g i x.val = 0}

theorem Window.projected (h : Window f g U W a b)
    {ι : Type} {T : Triangulation U ι} (ht : Stratifies (family U a) (marks U b) T) :
    Projected f g U W T := by
  let p := projection f U W
  let q := proj (family U a)
  have ha : Continuous (family U a) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
      (h.coeff i _ y.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have ep : p = q ∘ h.chart := rfl
  have hp : IsProperMap p := (proper ha).comp h.chart.isProperMap
  have ho : IsOpenMap p := (isOpenMap ha).comp h.chart.isOpenMap
  have hf (y : U) : (p ⁻¹' {y}).Finite := by
    rw [ep,Set.preimage_comp]
    exact (finite _ y).preimage h.chart.injective.injOn
  have he (y : U) : (p ⁻¹' {y}).ncard = (q ⁻¹' {y}).ncard := by
    rw [ep,Set.preimage_comp]
    exact h.chart.bijective.bijOn_preimage.ncard_eq
  have htotal : ∀ {y z}, Shared T y z → (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard :=
    fun {y z} e => (he y).trans ((ht.total e).trans (he z).symm)
  refine ⟨hp,ho,hf,branch_on_faces hp ho hf htotal,htotal,?_,h.traces ht⟩
  intro i y z e
  have hj (w : U) :
      ({x | g i x.val = 0} ∩ p ⁻¹' {w}).ncard =
        (cut (family U a) (marks U b) i ∩ q ⁻¹' {w}).ncard := by
    have eq : {x | g i x.val = 0} ∩ p ⁻¹' {w} =
        h.chart ⁻¹' (cut (family U a) (marks U b) i ∩ q ⁻¹' {w}) :=
      Set.ext fun x => and_congr_left' (h.aux _ x.property.1 x.property.2 i)
    rw [eq]
    exact h.chart.bijective.bijOn_preimage.ncard_eq
  exact (hj y).trans ((ht.marked i e).trans (hj z).symm)

/-- A simultaneous base and hypersurface theorem in all complex dimensions. -/
theorem complex_projection [Finite I] [FiniteDimensional ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hf : AnalyticAt ℂ f 0) (hn : ¬ ∀ᶠ x in 𝓝 (0 : V × ℂ), f x = 0)
    (hg : ∀ i, AnalyticAt ℂ (g i) 0) {O : Set (V × ℂ)} (ho : O ∈ 𝓝 0) :
    ∃ (L : (V × ℂ) ≃L[ℂ] (V × ℂ)) (U : Set V) (W : Set ℂ),
      IsOpen U ∧ 0 ∈ U ∧ IsOpen W ∧ 0 ∈ W ∧ L '' (U ×ˢ W) ⊆ O ∧
      ∃ ι : Type, ∃ T : Triangulation U ι,
        Projected (f ∘ L) (fun i => g i ∘ L) U W T := by
  obtain ⟨L,n,a,b,ha,h0,hb,he⟩ := linear_equations hf hn hg
  have hL : L ⁻¹' O ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨A,W,h,hs⟩ := choose_window (f := f ∘ L) (g := fun i => g i ∘ L) ha h0 hb he hL
  let _ : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  obtain ⟨U,hu,hz,hsub,ι,T,ht,_⟩ := strata_local (a := a) (b := b)
    (fun i => (ha i).restrictScalars) (fun i j => (hb i j).restrictScalars)
    (h.base.mem_nhds h.center)
  have H : Window (f ∘ L) (fun i => g i ∘ L) U W a b :=
    ⟨hu,hz,h.disk,h.zero,fun i y hy => h.coeff i y (hsub hy),
      fun i j y hy => h.rest i j y (hsub hy),fun y hy => h.inside y (hsub hy),
      fun x hx => h.main x ⟨hsub hx.1,hx.2⟩,fun x hx => h.aux x ⟨hsub hx.1,hx.2⟩⟩
  exact ⟨L,U,W,hu,hz,h.disk,h.zero,image_subset_iff.mpr (fun _ hx => hs ⟨hsub hx.1,hx.2⟩),
    ι,T,H.projected ht⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
