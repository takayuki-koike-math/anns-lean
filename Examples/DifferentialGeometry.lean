module

import ANNS

noncomputable section
open Set Function
open scoped ContDiff Manifold

-- The polar height has the expected critical value and nondegenerate second derivative.
example : ANNS.CircleHeight.lower 0 = -1 ∧ deriv ANNS.CircleHeight.lower 0 = 0 ∧
    deriv (deriv ANNS.CircleHeight.lower) 0 = 1 := ANNS.CircleHeight.lower_at_zero

-- The Morse indices are dimensions of maximal negative definite subspaces.
example : sigNeg (ANNS.TorusHeight.hessian 0 0).toQuadraticForm' = 2 :=
  ANNS.TorusHeight.four_indices.1

-- A surjective family has a smooth global right inverse for trivial bundles.
example : ∃ S : ℝ → ℝ →L[ℝ] (ℝ × ℝ),ContDiff ℝ ∞ S ∧
    ∀ t,(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (S t)=ContinuousLinearMap.id ℝ ℝ :=
  ANNS.SmoothRightInverse.exists_global_smooth_rightInverse
    (B := fun _ : ℝ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ) contDiff_const
    (fun _ y ↦ ⟨(y,0),rfl⟩)

-- With zero Christoffel symbols, the actual first-order spray has straight-line solutions.
example {n : ℕ} (x w : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (x+u • w,w))
      (ANNS.GeodesicSprayCoordinates.spray (fun _ _ _ _ ↦ 0) (x+t • w,w)) t := by
  apply (ANNS.GeodesicSprayCoordinates.first_order_iff _ _ _ t).mpr
  constructor
  · simpa using ((hasDerivAt_id t).smul_const w).const_add x
  · have hz : ANNS.GeodesicSprayCoordinates.acceleration
        (fun _ _ _ _ ↦ 0) (x+t • w) w = 0 := by
      ext i
      simp [ANNS.GeodesicSprayCoordinates.acceleration]
    rw [hz]
    exact hasDerivAt_const t w

-- The flow theorem applies directly to an arbitrary compact smooth manifold.
example {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
    (v : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M))) :
    ∃ ε > 0,∃ φ,ANNS.ManifoldLocalFlows.IsFlow v (Ioo (-ε) ε ×ˢ (univ : Set M)) φ :=
  ANNS.ChapterI.proposition_8_2_compact v hv

-- Any continuous homotopy between smooth circle maps admits a smooth real-time
-- extension with the same endpoints, using the proved radial retraction.
example {f g : C(Circle,Circle)}
    (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f)
    (hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g)
    (H : ContinuousMap.Homotopy f g) :
    ∃ K : ℝ × Circle → Circle,
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 1) ∞ K ∧
      (∀ x,K (0,x)=f x) ∧ (∀ x,K (1,x)=g x) := by
  let : Fact (Module.finrank ℝ ℂ=1+1) := finrank_real_complex_fact'
  exact ANNS.SphereSmoothHomotopy.exists_smooth (F := ℂ) (n := 1) (1 : Circle) hf hg H
