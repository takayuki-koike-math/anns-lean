module

public import ANNS.ChapterI.EllipticSquareRefinement
public import ANNS.ChapterI.SobolevWeightWindow

/-! # Highest-order control on a refined bundle chart

The actual coordinate output is the matrix expression for Q. Refinement
makes the raw input available on an open set containing the full support
of the new weight, including points at which it vanishes.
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

    (R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem carrier_in_window (i : R.Index) (j : P.Index)
    (he : R.chart i = P.chart j) (hs : tsupport (R.weight i) ⊆ support (P.weight j)) :
    C.sobolevCarrier R i ⊆ C.weightWindow P j := by
  rintro _ ⟨x,hx,rfl⟩
  have ht := R.subordinate i hx
  rw [he] at ht ⊢
  exact ⟨(C.chart _).map_source ht,by rw [mem_preimage,(C.chart _).left_inv ht]; exact hs hx⟩

variable {m : ℕ} (Q : C.DifferentialOperator m)

theorem elliptic_chart_null {k : ℕ} {f : ℕ → C.compatible}
    (h₁ : Tendsto (fun t ↦ C.sobolevInclusion P (k+m-1) (f t)) atTop (𝓝 0))
    (h₂ : Tendsto (fun t ↦ C.sobolevInclusion R k (Q.map (f t))) atTop (𝓝 0))
    (i : R.Index) (j : P.Index) (he : R.chart i = P.chart j)
    (hs : tsupport (R.weight i) ⊆ support (P.weight j))
    {D : ℝ} (hd : TopControlled (Q.coefficients (R.chart i)) (C.sobolevCarrier R i) D)
    {p : ℕ} (hp : p = k+m) (α : MultiIndex n p) (b : Fin r) :
    Tendsto (fun t ↦ ‖jet α (C.sobolevCoordinateLM R i b (f t))‖) atTop (𝓝 0) := by
  let U := C.weightWindow P j
  let K := C.sobolevCarrier R i
  have hU := C.weightWindow_open P j
  have hK := C.sobolevCarrier_compact R i
  have hu := C.carrier_in_window P R i j he hs
  have ht : U ⊆ (C.chart (R.chart i)).target := by rw [he]; exact inter_subset_left
  let F := fun b t y ↦ C.coordinateValue (f t) (R.chart i) y b
  have hf (a : Fin r) : NullJets U K (k+m-1) (F a) := by
    unfold F
    rw [he]
    exact C.null_unweighted P h₁ j a hK hu
  have ho (a : Fin r) : NullJets U K k (fun t y ↦ C.weightFunction R i y *
      CoordinatePDE.applyOperator (Q.coefficients (R.chart i)) (fun z b ↦ F b t z) y a) := by
    refine (C.sobolev_null_words R h₂ i a U K).congr hU hu ?_
    intro t y hy
    rw [sobolevCoordinate,indicator_of_mem (ht hy)]
    change C.weightFunction R i y * C.coordinateValue (Q.map (f t)) (R.chart i) y a = _
    rw [Q.expression _ _ y (ht hy)]
  refine local_top_tendsto hU hu hK (fun z a d ↦ (Q.smooth (R.chart i) z a d).mono ht)
    ((C.weightFunction_smooth R i).mono ht) hf ho hd
    (fun t a ↦ C.sobolevCoordinateLM R i a (f t))
    (fun t a ↦ C.sobolev_coordinate_support R (f t) i a) ?_ hp (by omega) α b
  intro t a y hy
  change C.sobolevCoordinate R (f t) i a y = _
  rw [sobolevCoordinate,indicator_of_mem (ht hy)]
  rfl

end ANNS.SmoothBundle.CoordinateCover
