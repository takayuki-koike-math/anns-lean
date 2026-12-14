import ANNS.ChapterI.FlatHomotopyInvariance
import ANNS.ChapterI.FlatCylinderCohomology

open ANNS ANNS.FlatMaps ANNS.CousinData
open scoped Manifold ContDiff

variable {ι M G : Type*} [TopologicalSpace M] [Group G] [TopologicalSpace G]
open NativeOpenFlat
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]




local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,ℝ × E)

variable {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
variable {X V₀ : Type*} [TopologicalSpace X] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] [ChartedSpace V₀ X] [IsManifold 𝓘(ℝ,V₀) ∞ X]
    (c : Cocycle ι X G) (hc : c.IsFlat)
    (H : ManifoldHomotopy.Data (E:=V₀) (M:=X) (V:=E) (N:=M))
local notation "K" => 𝓘(ℝ,V₀)

variable (f g : C(M,X)) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V₀) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V₀) ∞ g)
    (A : SmoothBundle.AdaptedCenters (E:=V₀) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ)
      ((c.pullback f).NativeFiber (F:=Fin r → ℂ) (c.pullback_isFlat _ hc)))
    (B : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ)
      ((c.pullback g).NativeFiber (F:=Fin r → ℂ) (c.pullback_isFlat _ hc)))

example (h₀ : ∀ x,H.map (0,x)=f x) (h₁ : ∀ x,H.map (1,x)=g x) :
    ∃ P : Along (c.pullback g) (c.pullback f) id,
      (∀ x,∃ w : unitInterval → G,IsTransport c (fun t : unitInterval ↦ H.map (t,x)) 0 w ∧
        P.val x=(w 1)⁻¹) ∧
      ∀ p, (canonical c hc f).onTop hc (c.pullback_isFlat _ hc) A D hf p=
        (P.onTop (c.pullback_isFlat _ hc) (c.pullback_isFlat _ hc) B D contMDiff_id p).comp
          ((canonical c hc g).onTop hc (c.pullback_isFlat _ hc) A B hg p) :=
  homotopy_invariance c hc H f g hf hg A D B h₀ h₁
