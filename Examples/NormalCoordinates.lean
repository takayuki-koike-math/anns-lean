import ANNS.ChapterI.NativeExponentialDerivative

open ANNS.NormalGeometry Set Bundle
open scoped Manifold ContDiff

noncomputable section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (g : NativeMetric E M)

example {s : Set ℝ} (hs : IsOpen s)
    {c : ℝ → TangentBundle 𝓘(ℝ,E) M} (hc : ContinuousOn c s) :
    IsMIntegralCurveOn (I:=𝓘(ℝ,E).prod 𝓘(ℝ,E)) c (nativeSpray g) s ↔
      GeodesicOn g (position c) s ∧ HasVelocityOn c s :=
  integral_iff_geodesic g hs hc

variable [T2Space M]

example : ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (exponential g) (expDomain g) :=
  exponential_smooth g

example (p : M) {v : TangentSpace 𝓘(ℝ,E) p} (hv : v ∈ (normalMap g p).source) :
    ∃ c : ℝ → TangentBundle 𝓘(ℝ,E) M, c 0=⟨p,v⟩ ∧ position c 1=normalMap g p v ∧
      GeodesicOn g (position c) Time ∧ HasVelocityOn c Time :=
  normal_path g p hv
