module

public import ANNS.ChapterIII.CupSample
public import ANNS.ChapterIII.CupScaledOrientation

/-! # Tangent limits of active sites along an ultrafilter -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology ContDiff

namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ} {b : A.Pure n}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : SmoothRetract b E)
  {ι : Type} {l : Ultrafilter ι} {t : ι → ℝ} {δ : ℝ} {a : ι → E}
  {v : ι → Fin (2*n+1) → E}

/-- Compactness is only needed for the center. With its limit given, a single
active site has a tangent limit because its scaled displacement is bounded. -/
theorem active_site_scaled_limit {x : M} {w : ι → E}
    (ht0 : Tendsto t (l : Filter ι) (𝓝 0))
    (B : ∀ i, Sample (range R.emb) (2*n) δ (t i))
    (ha : ∀ i, a i ∈ range R.emb) (hx : Tendsto a (l : Filter ι) (𝓝 (R.emb x)))
    (hw : ∀ i, (B i).Active (a i) (w i)) :
    ∃ u : E, Tendsto (fun i => (t i)⁻¹ • ((B i).f (w i) - a i)) (l : Filter ι) (𝓝 u) ∧
      fderiv ℝ R.proj (R.emb x) u = u := by
  let y : ι → E := fun i => (B i).f (w i)
  let d : ι → E := fun i => (t i)⁻¹ • (y i - a i)
  have hm : ∀ᶠ i in (l : Filter ι), d i ∈ Metric.closedBall (0 : E) 2 := by
    apply Eventually.of_forall
    intro i
    have hi := (B i).pos
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hi.le),inv_mul_le_iff₀ hi,← dist_eq_norm]
    rw [mul_comm]
    exact (hw i).2.1.le
  obtain ⟨u,_,hd⟩ := (isCompact_closedBall (0 : E) 2).ultrafilter_le_nhds' (l.map d) hm
  have hu : Tendsto d (l : Filter ι) (𝓝 u) := hd
  have hy : Tendsto y (l : Filter ι) (𝓝 (R.emb x)) := by
    have h := (ht0.smul hu).add hx
    rw [zero_smul,zero_add] at h
    refine h.congr fun i => ?_
    simp only [d,smul_inv_smul₀ (B i).pos.ne',sub_add_cancel]
  have hD := (R.contDiffAt_proj (y:=R.emb x) ⟨x,rfl⟩).hasStrictFDerivAt_fderiv (by simp)
  refine ⟨u,hu,Scaled.secant_fixed hD (Eventually.of_forall fun i => (B i).pos) hy hx hu ?_ ?_⟩
  · exact Eventually.of_forall fun i => R.proj_of_mem ((B i).site (w i) (hw i).1)
  · exact Eventually.of_forall fun i => R.proj_of_mem (ha i)

theorem active_scaled_limit [CompactSpace M]
    (ht0 : Tendsto t (l : Filter ι) (𝓝 0))
    (B : ∀ i, Sample (range R.emb) (2*n) δ (t i))
    (ha : ∀ i, a i ∈ range R.emb) (hv : ∀ i j, (B i).Active (a i) (v i j)) :
    ∃ (x : M) (u : Fin (2*n+1) → E),
      Tendsto a (l : Filter ι) (𝓝 (R.emb x)) ∧
      (∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - a i)) (l : Filter ι) (𝓝 (u j))) ∧
      (∀ j, fderiv ℝ R.proj (R.emb x) (u j) = u j) := by
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (isCompact_range R.continuous_emb).ultrafilter_le_nhds'
    (l.map a) (show ∀ᶠ i in (l : Filter ι), a i ∈ range R.emb from Eventually.of_forall ha)
  choose u hu hf using fun j => R.active_site_scaled_limit (w:=fun i => v i j)
    (x:=x) ht0 B ha hx (fun i => hv i j)
  exact ⟨x,u,hx,hu,hf⟩

end ANNS.ChapterIII.IntersectionCup.SmoothRetract
