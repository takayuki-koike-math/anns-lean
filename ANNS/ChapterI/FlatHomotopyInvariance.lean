module

public import ANNS.ChapterI.FlatHomotopyWindow

/-! # I.8.42. The endpoint identity for the original homotopy on a neighborhood of the cylinder. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData CousinData.Cocycle LinearOpenPresheaf
variable {ι T M G : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [Group G] [TopologicalSpace G] {d : Cocycle ι (T × M) G} {U V : Opens M}

open NativeOpenFlat
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]


attribute [local instance] charts smooth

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

/-- I.8.42. The same flat identification works simultaneously in all degrees.
Its value is characterized by parallel transport on the original parameter paths, including the unmodified endpoint values. -/
theorem homotopy_invariance (h₀ : ∀ x,H.map (0,x)=f x) (h₁ : ∀ x,H.map (1,x)=g x) :
    ∃ P : Along (c.pullback g) (c.pullback f) id,
      (∀ x,∃ w : unitInterval → G,IsTransport c (fun t : unitInterval ↦ H.map (t,x)) 0 w ∧
        P.val x=(w 1)⁻¹) ∧
      ∀ p, (canonical c hc f).onTop hc (c.pullback_isFlat _ hc) A D hf p=
        (P.onTop (c.pullback_isFlat _ hc) (c.pullback_isFlat _ hc) B D contMDiff_id p).comp
          ((canonical c hc g).onTop hc (c.pullback_isFlat _ hc) A B hg p) := by
  have e₀ : (slowed H).comp (slice M 0)=f :=
    ContinuousMap.ext fun y ↦ (endpoints_slowed H 0 (.inl rfl) y).trans (h₀ y)
  have e₁ : (slowed H).comp (slice M 1)=g :=
    ContinuousMap.ext fun y ↦ (endpoints_slowed H 1 (.inr rfl) y).trans (h₁ y)
  subst f
  subst g
  exact ⟨inverseTransport c hc (slowed H) 0 1 E,inverseTransport_closed c hc H,
    homotopy_formula c hc (slowed H) 0 1 A D B (slowed_smooth H)⟩

end ANNS.FlatMaps
