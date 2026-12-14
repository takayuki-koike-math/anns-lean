import ANNS

open Set Function
open scoped Topology ContDiff

-- Nonlinear superposition is smooth in the uniform norm on the full curve space.
example : ContDiff ℝ ∞ (fun g : C(ANNS.CurveCalculus.UnitInterval, ℝ) ↦
    (⟨fun x : ℝ ↦ x ^ 2, by fun_prop⟩ : C(ℝ, ℝ)).comp g) :=
  ANNS.CurveCalculus.contDiff_postcomp _ (contDiff_id.pow 2)

-- The actual Picard integral operator, jointly in time, initial value and curve.
example : ContDiff ℝ ∞ (ANNS.CurveCalculus.picard
    (⟨fun x : ℝ ↦ x ^ 2, by fun_prop⟩ : C(ℝ, ℝ))) :=
  ANNS.CurveCalculus.contDiff_picard _ (contDiff_id.pow 2)

-- The former Lee D.5 proposition now has a theorem, without an input parameter.
example : ANNS.Inputs.FlowRegularity (ℝ × ℝ) := ANNS.Inputs.flowRegularity _

-- The exact series metric has the original topology and uniformly bounded diameter.
example {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p) :
    E ≃ₜ ANNS.Frechet.MetricModel p := ANNS.Frechet.seriesHomeomorph hp

example (p : ℕ → Seminorm ℂ ℂ) (x y : ℂ) : ANNS.Frechet.seriesDistance p x y ≤ 2 :=
  ANNS.Frechet.seriesDistance_le_two p x y

-- A concrete projective sequence: each bonding map is the identity on C.
example : CompleteSpace (ANNS.Frechet.projectiveLimit (F := fun _ ↦ ℂ)
    (fun _ : ℕ ↦ ContinuousLinearMap.id ℂ ℂ)) :=
  (ANNS.Frechet.projectiveLimit_closed _).isComplete.completeSpace_coe

example {X : Type*} [TopologicalSpace X]
    (f : X → ANNS.Frechet.projectiveLimit (F := fun _ ↦ ℂ) (fun _ : ℕ ↦ ContinuousLinearMap.id ℂ ℂ)) :
    Continuous f ↔ ∀ j, Continuous (fun x ↦ (f x).val j) :=
  ANNS.Frechet.continuous_into_projectiveLimit_iff _ f

-- The smooth-function space is actual functions; completeness is not assumed here.
example {U : Set ℝ} (hU : IsOpen U) (K : ANNS.SmoothFunctions.CompactCover U) :
    TopologicalSpace.MetrizableSpace (ANNS.SmoothFunctions.Space hU K) :=
  ANNS.SmoothFunctions.metrizable hU K

-- The compatible uniformity is complete when the compacts cover locally.
example {U : Set ℝ} (hU : IsOpen U) (K : ANNS.SmoothFunctions.CompactCover U)
    (hK : K.CoversLocally) : CompleteSpace (ANNS.SmoothFunctions.Space hU K) :=
  ANNS.SmoothFunctions.completeSpace hU K hK

-- Closed TVS-bounded sets are compact in the actual smooth-function space.
example {U : Set ℝ} (hU : IsOpen U) (K : ANNS.SmoothFunctions.CompactCover U)
    (hK : K.CoversLocally) {B : Set (ANNS.SmoothFunctions.Space hU K)}
    (hc : IsClosed B) (hb : Bornology.IsVonNBounded ℂ B) : IsCompact B :=
  ANNS.SmoothFunctions.isCompact_of_closed_bounded hU K hK hc hb

example {U : Set ℝ} (hU : IsOpen U) (hUn : U.Nonempty)
    (K : ANNS.SmoothFunctions.CompactCover U) : ¬ IsNormableSpace ℂ (ANNS.SmoothFunctions.Space hU K) :=
  ANNS.SmoothFunctions.not_isNormableSpace hU hUn K

-- The Appendix's increasing quotient seminorms give the actual quotient topology.
example {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] {p : ℕ → Seminorm ℂ E}
    (hp : WithSeminorms p) (S : Submodule ℂ E) :
    WithSeminorms (ANNS.Frechet.increasingQuotientSeminorms p S) :=
  ANNS.Frechet.quotient_withIncreasingSeminorms hp S

-- The fixed-support space is mathlib's own type and topology.
example (K : TopologicalSpace.Compacts ℝ) :
    CompleteSpace (ANNS.SmoothSupported.Space K) := ANNS.SmoothSupported.completeSpace K

example {K L : TopologicalSpace.Compacts ℝ} (h : K ≤ L) :
    Topology.IsClosedEmbedding (ANNS.SmoothSupported.inclusion h) :=
  ANNS.SmoothSupported.inclusion_isClosedEmbedding h

-- The Appendix Baire argument applies to mathlib's actual LF topology.
example (U : TopologicalSpace.Opens ℝ) (hU : (U : Set ℝ).Nonempty)
    (K : ANNS.SmoothFunctions.CompactCover (U : Set ℝ))
    (hn : ∀ j, K.sets j ⊆ interior (K.sets (j + 1))) :
    ¬ TopologicalSpace.IsCompletelyMetrizableSpace (ANNS.TestFunctions.Space U) :=
  ANNS.TestFunctions.not_completelyMetrizable U hU K
    (K.coversLocally_of_nested hn) (K.monotone_of_nested hn)

example (U : TopologicalSpace.Opens ℝ) {K : TopologicalSpace.Compacts ℝ}
    (hKU : (K : Set ℝ) ⊆ U) : Topology.IsClosedEmbedding (ANNS.TestFunctions.inclusion U hKU) :=
  ANNS.TestFunctions.inclusion_isClosedEmbedding U hKU

-- Smooth higher derivatives are symmetric; analyticity is not required.
example {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) {f : (Fin 2 → ℝ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {x : Fin 2 → ℝ} (hx : x ∈ U)
    (m : ℕ) (v : Fin m → (Fin 2 → ℝ)) (σ : Equiv.Perm (Fin m)) :
    iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v :=
  ANNS.SmoothPartials.iteratedFDeriv_comp_perm hU hf v σ hx

-- ANNS's literal multiindices (natural tuples of total degree m) give its topology.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (K : TopologicalSpace.Compacts E) :
    WithSeminorms (ANNS.SmoothSupported.annsSeminorm b K) :=
  ANNS.SmoothSupported.withANNSseminorms b K

-- Completeness is now proved for the original LF topology, without an input hypothesis.
example (U : TopologicalSpace.Opens ℝ)
    (K : ANNS.SmoothFunctions.CompactCover (U : Set ℝ))
    (hK : K.CoversLocally) (hm : Monotone K.sets) :
    CompleteSpace (ANNS.TestFunctions.Space U) := ANNS.TestFunctions.completeSpace U K hK hm

-- A bounded family has a single compact support.
example (U : TopologicalSpace.Opens ℝ)
    (K : ANNS.SmoothFunctions.CompactCover (U : Set ℝ))
    (hK : K.CoversLocally) (hm : Monotone K.sets)
    {B : Set (ANNS.TestFunctions.Space U)} (hB : Bornology.IsVonNBounded ℝ B) :
    ∃ n, ∀ f ∈ B, tsupport f ⊆ K.sets n := ANNS.TestFunctions.bounded_subset_stage U K hK hm hB

-- The general Frechet theorem applies to a surjection between countable products.
example (f : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ)) (hf : Surjective f) : IsOpenMap f :=
  ANNS.FrechetOpen.isOpenMap_frechet f hf

example (f : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ)) : IsMeagre (Set.range f) ∨ Surjective f :=
  ANNS.FrechetOpen.meagre_or_surjective f

-- Both directions of the complex Frechet closed-range theorem use actual topologies.
example (f : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ)) :
    IsClosed (f.range : Set (ℕ → ℂ)) ↔
      IsClosed ((ANNS.DualPair.weakTranspose f).range : Set (WeakDual ℂ (ℕ → ℂ))) :=
  ANNS.Frechet.closed_range_iff_closed_transpose f

-- The regular Heaviside distribution differentiates to the actual Dirac functional.
example : ANNS.Distribution.RealLine.derivative
    (ANNS.Distribution.RealLine.regular ANNS.Distribution.RealLine.heavisideFunction
      ANNS.Distribution.RealLine.heaviside_locallyIntegrable) =
      ANNS.Distribution.RealLine.delta 0 := ANNS.Distribution.RealLine.derivative_heavisideFunction

-- The concrete C-infinity-to-strong-dual inclusion is injective.
example : Injective ANNS.Distribution.RealLine.standardEmbedding :=
  ANNS.Distribution.RealLine.smoothEmbedding_injective _ _ _

-- I.6.56 also applies to a nonnormable Frechet space, without a Schwartz input.
example (T K : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ)) (hT : Surjective T)
    (hK : IsCompactOperator K) :
    FiniteDimensional ℂ ((ℕ → ℂ) ⧸ (T + K).range) ∧
      T2Space ((ℕ → ℂ) ⧸ (T + K).range) ∧
      IsClosed ((T + K).range : Set (ℕ → ℂ)) :=
  ANNS.CompactPerturbation.schwartz T K hT hK

-- I.6.57(ii): the quotient in the conclusion retains its actual quotient topology.
example (r b : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ)) (S : Submodule ℂ (ℕ → ℂ))
    (h : S ≤ b.range.comap r.toLinearMap)
    (hsurj : Surjective (ANNS.CompactCohomology.inducedMap r S b h))
    (hr : IsCompactOperator r) :
    FiniteDimensional ℂ ((ℕ → ℂ) ⧸ b.range) ∧ T2Space ((ℕ → ℂ) ⧸ b.range) ∧
      IsClosed (b.range : Set (ℕ → ℂ)) :=
  ANNS.CompactCohomology.finiteDimensional_hausdorff r S b h hsurj hr
