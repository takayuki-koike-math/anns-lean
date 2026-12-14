module

public import ANNS.ChapterI.EllipticBundleWeights
public import ANNS.ChapterI.EllipticRapidApproximation

/-! # Unweighted coordinate control for rapid approximants to a bundle equation

All scalings take place in the original section space and use the coordinate expression of Q.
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


variable {m : ℕ} (Q : C.DifferentialOperator m)
    {s : ℕ → C.compatible} {σ : ℕ → ℂ} {U : Set (Chart n)}

def RapidEquation (s : ℕ → C.compatible) (f : C.compatible) : Prop :=
  ∀ p : ℕ,Tendsto (fun t ↦ C.sobolevInclusion P 0
    (((stepSize t : ℂ)⁻¹ ^ p) • (Q.map (s t) - f))) atTop (𝓝 0)

theorem local_scaled_sequence {k : ℕ} {u : C.SobolevSpace P k}
    (hs : Tendsto (fun t ↦ C.sobolevInclusion P k (s t)) atTop (𝓝 u))
    (hσ : Tendsto σ atTop (𝓝 0)) (j : P.Index) (a : Fin r) (hu : U ⊆ C.weightWindow P j) :
    LocalJets U k (fun t x ↦ C.coordinateValue (σ t • s t) (P.chart j) x a) := by
  have ht : Tendsto (fun t ↦ C.sobolevInclusion P k (σ t • s t)) atTop (𝓝 0) := by
    simpa only [map_smul,show (0:ℂ) • u = 0 from _root_.zero_smul ℂ u] using hσ.smul hs
  intro K hk hK
  have hh := C.null_unweighted P ht j a hK (hk.trans hu)
  exact ⟨fun t ↦ (hh.smooth t).mono hu,hh.small⟩

theorem local_scaled_residual {f : C.compatible} (hr : C.RapidEquation P Q s f)
    (hσ : Tendsto σ atTop (𝓝 0)) (j : P.Index) (a : Fin r) (hu : U ⊆ C.weightWindow P j) :
    RapidNull U (fun t x ↦ operatorFamily (Q.coefficients (P.chart j))
      (fun b t y ↦ C.coordinateValue (σ t • s t) (P.chart j) y b) a t x -
        σ t * C.coordinateValue f (P.chart j) x a) := by
  intro p
  let v := fun t ↦ ((stepSize t : ℂ)⁻¹ ^ p) • (Q.map (s t) - f)
  have h : LocallyNull U (fun t x ↦ C.coordinateValue (v t) (P.chart j) x a) :=
    fun K hk hK ↦ (C.null_unweighted P (hr p) j a hK (hk.trans hu)).value
  refine (h.scale hσ).congr ?_
  intro t x hx
  have ht : x ∈ (C.chart (P.chart j)).target := (hu hx).1
  dsimp only [operatorFamily]
  rw [← Q.expression (σ t • s t) (P.chart j) x ht]
  simp only [v,← C.coordinateEvaluation_apply _ _ ht,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul]
  ring

end ANNS.SmoothBundle.CoordinateCover
