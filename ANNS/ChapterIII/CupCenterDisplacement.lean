module

public import ANNS.ChapterIII.CupScaledOrientation

/-! # Displacement of centers of intersecting retracted simplices

The barycentric parameters need not be chosen continuously. Compactness
provides their limits along an ultrafilter. After projection, the common
image cancels in the difference of the two rescaled secants.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

open Set Function Filter TopologicalSpace
open scoped Classical Topology
open ANNS.SimplexCurrents
open ANNS.ChapterIII.ComplexTangent

namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry

variable {ι : Type} {p n : ℕ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {t : ι → ℝ} {a b : ι → E} {x y : E}
  {v w : ι → Fin (p+1) → E} {u z : Fin (p+1) → E}
  {α β : ι → ModelSpace p}

section Blend
variable {l : Filter ι}

/-- Convergence of the vertices to one point suffices for arbitrary
parameters in the simplex, with no convergence required of the parameters. -/
theorem tendsto_blend_eventually (hv : ∀ j, Tendsto (fun i => v i j) l (𝓝 x))
    (hα : ∀ᶠ i in l, α i ∈ simplex p) :
    Tendsto (fun i => blend (v i) (α i)) l (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : ∀ᶠ i in l, ∀ j, v i j ∈ Metric.ball x ε :=
    eventually_all.mpr fun j => (hv j).eventually (Metric.ball_mem_nhds x hε)
  filter_upwards [h,hα] with i hi hm
  exact blend_mem_ball hi hm

theorem tendsto_blend (hv : ∀ j, Tendsto (fun i => v i j) l (𝓝 x))
    (hα : ∀ i, α i ∈ simplex p) :
    Tendsto (fun i => blend (v i) (α i)) l (𝓝 x) :=
  tendsto_blend_eventually hv (Eventually.of_forall hα)

/-- With convergent parameters, rescaled vertices also determine the
rescaled position of the whole affine combination. -/
theorem tendsto_scaled_blend {q : ModelSpace p}
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hα : Tendsto α l (𝓝 q)) :
    Tendsto (fun i => (t i)⁻¹ • (blend (v i) (α i) - a i)) l (𝓝 (blend u q)) := by
  have hc : Continuous (fun s : (ModelSpace p →L[ℝ] E) × ModelSpace p => s.1 s.2) :=
    continuous_fst.clm_apply continuous_snd
  have hL := (hc.tendsto _).comp ((Scaled.blend_tendsto hv).prodMk_nhds hα)
  rw [blend_affine u]
  refine ((hv 0).add hL).congr ?_
  intro i
  change (t i)⁻¹ • (v i 0 - a i) + (t i)⁻¹ • blendLinear (v i) (α i) =
    (t i)⁻¹ • (blend (v i) (α i) - a i)
  rw [← smul_add,blend_affine,sub_add_eq_add_sub]

end Blend

variable {M : TopCat.{0}} {A : Atlas M} {pure : A.Pure n}
  [FiniteDimensional ℝ E] (R : SmoothRetract pure E) {l : Ultrafilter ι}

/-- If two retracted simplices meet, their limiting centers coincide and
their rescaled displacement converges to a tangent vector. -/
theorem center_displacement
    (ht : ∀ i, 0 < t i) (ht0 : Tendsto t (l : Filter ι) (𝓝 0))
    (ha : Tendsto a (l : Filter ι) (𝓝 x)) (hb : Tendsto b (l : Filter ι) (𝓝 y))
    (hx : x ∈ range R.emb) (hy : y ∈ range R.emb)
    (hma : ∀ i, a i ∈ range R.emb) (hmb : ∀ i, b i ∈ range R.emb)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) (l : Filter ι) (𝓝 (u j)))
    (hw : ∀ j, Tendsto (fun i => (t i)⁻¹ • (w i j - b i)) (l : Filter ι) (𝓝 (z j)))
    (hα : ∀ i, α i ∈ simplex p) (hβ : ∀ i, β i ∈ simplex p)
    (he : ∀ i, R.param (v i) (α i) = R.param (w i) (β i)) :
    x = y ∧ ∃ e : E, Tendsto (fun i => (t i)⁻¹ • (b i - a i)) (l : Filter ι) (𝓝 e) ∧
      fderiv ℝ R.proj x e = e := by
  have ht' : ∀ᶠ i in (l : Filter ι), 0 < t i := Eventually.of_forall ht
  have h₁ := tendsto_blend (scaled_vertices_tendsto ht' ht0 ha hv) hα
  have h₂ := tendsto_blend (scaled_vertices_tendsto ht' ht0 hb hw) hβ
  have hproj (i : ι) : R.proj (blend (v i) (α i)) = R.proj (blend (w i) (β i)) :=
    congrArg R.emb (he i)
  have hxy : x = y := by
    have hu := (R.contDiffAt_proj hx).continuousAt.tendsto.comp h₁
    have hz := (R.contDiffAt_proj hy).continuousAt.tendsto.comp h₂
    rw [R.proj_of_mem hx] at hu
    rw [R.proj_of_mem hy] at hz
    exact tendsto_nhds_unique (hu.congr hproj) hz
  subst y
  obtain ⟨q,_,hq⟩ := (simplex_isCompact p).ultrafilter_le_nhds' (l.map α)
    (show ∀ᶠ i in (l : Filter ι), α i ∈ simplex p from Eventually.of_forall hα)
  obtain ⟨r,_,hr⟩ := (simplex_isCompact p).ultrafilter_le_nhds' (l.map β)
    (show ∀ᶠ i in (l : Filter ι), β i ∈ simplex p from Eventually.of_forall hβ)
  have hD := (R.contDiffAt_proj hx).hasStrictFDerivAt_fderiv (by simp)
  have hs₁ := Scaled.secant_tendsto hD ht' h₁ ha
    (tendsto_scaled_blend hv (show Tendsto α (l : Filter ι) (𝓝 q) from hq))
  have hs₂ := Scaled.secant_tendsto hD ht' h₂ hb
    (tendsto_scaled_blend hw (show Tendsto β (l : Filter ι) (𝓝 r) from hr))
  let e := fderiv ℝ R.proj x (blend u q) - fderiv ℝ R.proj x (blend z r)
  have hd : Tendsto (fun i => (t i)⁻¹ • (b i - a i)) (l : Filter ι) (𝓝 e) := by
    refine (hs₁.sub hs₂).congr ?_
    intro i
    rw [← smul_sub,hproj,R.proj_of_mem (hma i),R.proj_of_mem (hmb i),
      sub_sub_sub_cancel_left]
  exact ⟨rfl,e,hd,Scaled.secant_fixed hD ht' hb ha hd
    (Eventually.of_forall fun i => R.proj_of_mem (hmb i))
    (Eventually.of_forall fun i => R.proj_of_mem (hma i))⟩

end ANNS.ChapterIII.IntersectionCup.SmoothRetract
