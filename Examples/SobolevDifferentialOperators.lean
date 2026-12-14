import ANNS

/-! Consumer examples for the proved forward estimate (32) and its unique extension. -/
noncomputable section
open ANNS Bundle
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : SmoothBundle.CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

example (k : ℕ) : C.SobolevSpace P (k+m) →L[ℂ] C.SobolevSpace P k :=
  C.differentialSobolev P Q k

example (k : ℕ) : ∃ c : ℝ,0 ≤ c ∧ ∀ f : C.compatible,
    ‖C.sobolevInclusion P k (Q.map f)‖ ≤ c * ‖C.sobolevInclusion P (k+m) f‖ :=
  C.differentialSobolev_bound P Q k

example (k : ℕ) (f : C.compatible) :
    C.differentialSobolev P Q k (C.sobolevInclusion P (k+m) f)=
      C.sobolevInclusion P k (Q.map f) := C.differentialSobolev_inclusion P Q k f

example {k l : ℕ} (hkl : k ≤ l) :
    (C.sobolevLower P hkl).comp (C.differentialSobolev P Q l)=
      (C.differentialSobolev P Q k).comp (C.sobolevLower P (Nat.add_le_add_right hkl m)) :=
  C.differentialSobolev_lower P Q hkl

example : Continuous Q.map := C.differentialOperator_continuous Q

example (K : Set M) (hK : IsClosed K) (f : C.compatible) (hf : f ∈ C.supported K) :
    Q.map f ∈ C.supported K := C.differentialOperator_supported Q hK f hf
