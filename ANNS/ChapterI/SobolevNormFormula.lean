module

public import ANNS.ChapterI.SobolevHilbertJets
public import ANNS.ChapterI.HilbertBasics

/-! # Exact coordinate-domain formula for the ANNS Sobolev norm

The completed Hilbert norm is the finite sum of integrals of the squared
canonical partials of χᵢs. This identifies the L² zero-extension construction
with the source formula on the actual chart domains, including every order
from zero to k and every complex fiber coefficient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

theorem sobolevPartial_eq {m : ℕ} (α : MultiIndex n m) (f : C.compatible)
    (i : P.Index) (a : Fin r) {x : Fin n → ℝ} (hx : x ∈ (C.chart (P.chart i)).target) :
    coordinatePartial (Pi.basisFun ℝ (Fin n)) α (C.sobolevCoordinate P f i a) x=
      coordinatePartial (Pi.basisFun ℝ (Fin n)) α (C.sobolevRaw P f i a) x := by
  rw [partial_eq_iteratedFDeriv _ isOpen_univ (C.sobolevCoordinate_smooth P f i a).contDiffOn α (mem_univ x),
    partial_eq_iteratedFDeriv _ (C.chart (P.chart i)).open_target (C.sobolevRaw_smooth P f i a) α hx]
  have he : C.sobolevCoordinate P f i a =ᶠ[𝓝 x] C.sobolevRaw P f i a := by
    filter_upwards [(C.chart (P.chart i)).open_target.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  exact congrArg (fun A : (Fin n → ℝ) [×m]→L[ℝ] ℂ ↦ A (Pi.basisFun ℝ (Fin n) ∘ canonicalDirections α))
    ((he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds)

theorem sobolevPartial_zero {m : ℕ} (α : MultiIndex n m) (f : C.compatible)
    (i : P.Index) (a : Fin r) {x : Fin n → ℝ} (hx : x ∉ (C.chart (P.chart i)).target) :
    coordinatePartial (Pi.basisFun ℝ (Fin n)) α (C.sobolevCoordinate P f i a) x=0 := by
  have hs := partial_tsupport_subset (Pi.basisFun ℝ (Fin n)) α (C.sobolevCoordinateLM P i a f)
  have hc : tsupport (C.sobolevCoordinate P f i a) ⊆ C.sobolevCarrier P i :=
    LocalCalculus.indicator_tsupport_subset (C.sobolevCarrier_compact P i).isClosed
      (C.sobolevRaw_zero P f i a)
  exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (C.sobolevCarrier_subset P i (hc (hs h))))

theorem sobolev_norm_sq (k : ℕ) (f : C.compatible) :
    ‖C.sobolevInclusion P k f‖^2=
      ∑ z : C.SobolevJetIndex P k,∫ x : Fin n → ℝ,
        ‖coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2.2.2 (C.sobolevCoordinate P f z.1 z.2.1) x‖^2 := by
  rw [C.sobolev_norm_eq P k,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro z _
  exact partialL2_norm_sq (Pi.basisFun ℝ (Fin n)) volume z.2.2.2 (C.sobolevCoordinateLM P z.1 z.2.1 f)

/-- The exact ANNS formula, on the coordinate domains, for the constructed Hilbert norm. -/
theorem sobolev_norm_sq_coordinates (k : ℕ) (f : C.compatible) :
    ‖C.sobolevInclusion P k f‖^2=
      ∑ z : C.SobolevJetIndex P k,∫ x in (C.chart (P.chart z.1)).target,
        ‖coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2.2.2 (C.sobolevRaw P f z.1 z.2.1) x‖^2 := by
  rw [C.sobolev_norm_sq P k]
  apply Finset.sum_congr rfl
  intro z _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (C.chart (P.chart z.1)).target)
    (fun x hx ↦ by rw [C.sobolevPartial_zero P z.2.2.2 f z.1 z.2.1 hx,norm_zero,zero_pow (by decide : 2 ≠ 0)])]
  apply setIntegral_congr_fun (C.chart (P.chart z.1)).open_target.measurableSet
  intro x hx
  exact congrArg (fun v : ℂ ↦ ‖v‖^2) (C.sobolevPartial_eq P z.2.2.2 f z.1 z.2.1 hx)

/-- The integral inner product in ANNS's first-linear convention. -/
theorem sobolev_innerANNS_integral (k : ℕ) (f g : C.compatible) :
    Hilbert.innerANNS (C.sobolevInclusion P k f) (C.sobolevInclusion P k g)=
      ∑ z : C.SobolevJetIndex P k,∫ x : Fin n → ℝ,
        Hilbert.innerANNS
          (coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2.2.2 (C.sobolevCoordinate P f z.1 z.2.1) x)
          (coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2.2.2 (C.sobolevCoordinate P g z.1 z.2.1) x) :=
  C.sobolev_inner_integral P k g f

end ANNS.SmoothBundle.CoordinateCover
