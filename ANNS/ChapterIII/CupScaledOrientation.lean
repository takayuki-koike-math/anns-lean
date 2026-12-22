module

public import ANNS.ChapterIII.CupScaledSecant
public import ANNS.ChapterIII.CupRetractSimplexOrientation

/-! # Orientation of retracted simplices with independent tangent limits -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology
open ANNS.SimplexCurrents
namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms

variable {ι : Type} {l : Filter ι} {p n : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {t : ι → ℝ} {a : ι → E} {v : ι → Fin (p+1) → E} {u : Fin (p+1) → E}

omit [FiniteDimensional ℝ E] in
theorem scaled_vertices_tendsto {x : E}
    (ht : ∀ᶠ i in l, 0 < t i) (ht0 : Tendsto t l (𝓝 0)) (ha : Tendsto a l (𝓝 x))
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j))) :
    ∀ j, Tendsto (fun i => v i j) l (𝓝 x) := by
  intro j
  have h := (ht0.smul (hv j)).add ha
  rw [zero_smul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [ht] with i hi
  rw [smul_inv_smul₀ hi.ne',sub_add_cancel]

omit [FiniteDimensional ℝ E] in
theorem blend_tendsto_uniform {x : E} (hv : ∀ j, Tendsto (fun i => v i j) l (𝓝 x)) :
    Tendsto (fun q : ι × ModelSpace p => blend (v q.1) q.2)
      (l ×ˢ 𝓟 (simplex p)) (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : ∀ᶠ i in l, ∀ j, v i j ∈ Metric.ball x ε :=
    eventually_all.mpr fun j => (hv j).eventually (Metric.ball_mem_nhds x hε)
  filter_upwards [Filter.prod_mem_prod h (Filter.mem_principal.mpr (Subset.refl (simplex p)))]
    with q hq
  exact blend_mem_ball hq.1 hq.2

/-- A left inverse at the limit reduces the ambient derivative to an endomorphism.
The left inverse is held fixed while both the simplex and derivative vary. -/
theorem eventually_injective_scaled_blend {D : E →L[ℝ] E} {B : ι → E →L[ℝ] E}
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hB : Tendsto B l (𝓝 D))
    (hu : LinearIndependent ℝ (fun j : Fin p => D (u j.succ - u 0))) :
    ∀ᶠ i in l, Injective ((B i).comp (blendLinear (v i))) := by
  let T := D.comp (blendLinear u)
  have hi : Injective T.toLinearMap := by
    intro x y he
    have h : T (x-y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
    simp only [T,ContinuousLinearMap.comp_apply,blendLinear_apply,map_sum,map_smul] at h
    funext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu (x-y) h i)
  obtain ⟨C,hC⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let P := C.toContinuousLinearMap
  have hL : (P.comp D).comp (blendLinear u) = ContinuousLinearMap.id ℝ (ModelSpace p) := by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun hC x
  have hP : Tendsto (fun i => P.comp (B i)) l (𝓝 (P.comp D)) :=
    ((show Continuous fun b : E →L[ℝ] E => P.comp b by fun_prop).tendsto D).comp hB
  have h := ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp
    (Scaled.blend_comp_tendsto hv hP)
  rw [hL] at h
  have hn : (ContinuousLinearMap.id ℝ (ModelSpace p)).det ≠ 0 := by
    change LinearMap.det (LinearMap.id : ModelSpace p →ₗ[ℝ] ModelSpace p) ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  filter_upwards [h.eventually (eventually_ne_nhds hn)] with i hi'
  change ((t i)⁻¹ • ((P.comp (B i)).comp (blendLinear (v i)))).det ≠ 0 at hi'
  rw [ContinuousLinearMap.det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot] at hi'
  intro x y hxy
  exact hi' (congrArg (fun z => (t i)⁻¹ • P z) hxy)

private theorem eventually_forall_on {α : Type} {S : Set α} {P : ι → α → Prop}
    (h : ∀ᶠ q : ι × α in l ×ˢ 𝓟 S, P q.1 q.2) : ∀ᶠ i in l, ∀ z ∈ S, P i z := by
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [hU] with i hUi z hz
  exact hUV (show (i,z) ∈ U ×ˢ V from ⟨hUi,Filter.mem_principal.mp hV hz⟩)

/-- A continuous family of ambient linear maps remains injective on all
affine tangent spaces if its limit is injective on the limiting edges. -/
theorem eventually_injective_blend_on {L : E → E →L[ℝ] E} {x : E}
    (hL : ContinuousAt L x) (hy : ∀ j, Tendsto (fun i => v i j) l (𝓝 x))
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hi : LinearIndependent ℝ (fun j : Fin p => L x (u j.succ - u 0))) :
    ∀ᶠ i in l, ∀ z ∈ simplex p,
      Injective ((L (blend (v i) z)).comp (blendLinear (v i))) := by
  let k := l ×ˢ 𝓟 (simplex p)
  have hf : Tendsto (fun q : ι × ModelSpace p => q.1) k l := tendsto_fst
  have hB : Tendsto (fun q : ι × ModelSpace p => L (blend (v q.1) q.2)) k (𝓝 (L x)) :=
    hL.tendsto.comp (blend_tendsto_uniform hy)
  apply eventually_forall_on
  exact eventually_injective_scaled_blend (ι:=ι × ModelSpace p) (l:=k) (u:=u)
    (v:=fun q => v q.1) (a:=fun q => a q.1) (t:=fun q => t q.1)
    (fun j => (hv j).comp hf) hB hi

variable {M : TopCat.{0}} {A : Atlas M} {b : A.Pure n}
    (R : SmoothRetract b E) {x : M}

/-- A single local display suffices. No compactness of the manifold is used. -/
theorem eventually_good_at_emb (hv : ∀ j, Tendsto (fun i => v i j) l (𝓝 (R.emb x))) :
    ∀ᶠ i in l, R.Good (v i) := by
  obtain ⟨c,hc⟩ := (line A).displays_cover x
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    ((R.isOpen_chart c).mem_nhds (R.emb_mem_chart c hc))
  have h' : ∀ᶠ i in l, ∀ j, v i j ∈ Metric.ball (R.emb x) r :=
    eventually_all.mpr fun j => (hv j).eventually (Metric.ball_mem_nhds _ hr)
  exact h'.mono fun _ hi => R.good_of_ball c h hi

/-- Uniform injectivity of the derivative on the whole closed simplex. -/
theorem eventually_injective_scaled_param
    (ht : ∀ᶠ i in l, 0 < t i) (ht0 : Tendsto t l (𝓝 0))
    (ha : Tendsto a l (𝓝 (R.emb x)))
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hu : LinearIndependent ℝ (fun j : Fin p => u j.succ - u 0))
    (hfix : ∀ j, fderiv ℝ R.proj (R.emb x) (u j) = u j) :
    ∀ᶠ i in l, ∀ z ∈ simplex p,
      Injective ((fderiv ℝ R.proj (blend (v i) z)).comp (blendLinear (v i))) := by
  have hi : LinearIndependent ℝ (fun j : Fin p => fderiv ℝ R.proj (R.emb x) (u j.succ - u 0)) := by
    simp only [map_sub,hfix]
    exact hu
  have hd : ContinuousAt (fderiv ℝ R.proj) (R.emb x) :=
    (R.contDiffAt_proj (y:=R.emb x) ⟨x,rfl⟩).continuousAt_fderiv (by simp)
  exact eventually_injective_blend_on hd (scaled_vertices_tendsto ht ht0 ha hv) hv hi

theorem eventually_signed_param {v : ι → Fin (2*n+1) → E} {u : Fin (2*n+1) → E}
    (ht : ∀ᶠ i in l, 0 < t i) (ht0 : Tendsto t l (𝓝 0))
    (ha : Tendsto a l (𝓝 (R.emb x)))
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hu : LinearIndependent ℝ (fun j : Fin (2*n) => u j.succ - u 0))
    (hfix : ∀ j, fderiv ℝ R.proj (R.emb x) (u j) = u j) :
    ∀ᶠ i in l, ∃ o : ℤ, (o = 1 ∨ o = -1) ∧ TopParameters.Signed A (R.param (v i)) o := by
  filter_upwards [R.eventually_good_at_emb (scaled_vertices_tendsto ht ht0 ha hv),
    R.eventually_injective_scaled_param ht ht0 ha hv hu hfix] with i hg hi
  exact R.exists_signed_param hg rfl (fun z hz => hi z (interior_subset hz))

end ANNS.ChapterIII.IntersectionCup.SmoothRetract
