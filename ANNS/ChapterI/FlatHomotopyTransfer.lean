module

public import ANNS.ChapterI.FlatProductEquivalence
public import ANNS.ChapterI.ParallelTransportPath
public import ANNS.ChapterI.FlatMapComposition

/-! # I.8.42. Pullback to one end of a smooth homotopy followed by inverse path transport. -/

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
    [ChartedSpace ℝ T] [IsManifold 𝓘(ℝ,ℝ) ∞ T] [T2Space T] [SigmaCompactSpace T] [ContractibleSpace T] [LocallyPathConnectedSpace T]

attribute [local instance] charts smooth

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,ℝ × E)

variable {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
variable {X V₀ : Type*} [TopologicalSpace X] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] [ChartedSpace V₀ X] [IsManifold 𝓘(ℝ,V₀) ∞ X]
    (c : Cocycle ι X G) (hc : c.IsFlat) (H : C(T × M,X)) (a b : T)
    (A : SmoothBundle.AdaptedCenters (E:=V₀) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ)
      ((c.pullback (H.comp (slice M a))).NativeFiber (F:=Fin r → ℂ) (c.pullback_isFlat _ hc)))
    (B : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ)
      ((c.pullback (H.comp (slice M b))).NativeFiber (F:=Fin r → ℂ) (c.pullback_isFlat _ hc)))
local notation "K" => 𝓘(ℝ,V₀)

def transferred (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] :
    Along c (c.pullback (H.comp (slice M a))) (H.comp (slice M b)) :=
  let P := vertical (c.pullback H) (c.pullback_isFlat _ hc) E a
  (canonical c hc H).comp
    (reverse P (s:=slice M b) (fun _ ↦ rfl) (slice M b).continuous) (slice M b).continuous

omit [ChartedSpace ℝ T] [T2Space M] [T2Space T] [SigmaCompactSpace M] [SigmaCompactSpace T]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,ℝ) ∞ T] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,V₀) ∞ X] [FiniteDimensional ℝ V₀]

theorem transferred_val (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] (x : M) : (transferred c hc H a b E).val x=
    (transport (c.pullback H) (c.pullback_isFlat _ hc) E a (b,x))⁻¹ :=
  mul_one _

theorem transferred_start (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] :
    transferred c hc H a a E=canonical c hc (H.comp (slice M a)) := by
  apply Along.eq_of_val
  intro x
  rw [transferred_val,transport_start,inv_one]
  rfl

/-- As a bundle map over the identity this is precisely the inverse transport. -/
def inverseTransport (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] :
    Along (c.pullback (H.comp (slice M b))) (c.pullback (H.comp (slice M a))) id :=
  (transferred c hc H a b E).onBundle (H.comp (slice M b)).continuous

theorem inverseTransport_spec (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] (x : M) : ∃ w : T → G,
    IsTransport c (fun t ↦ H (t,x)) a w ∧ (inverseTransport c hc H a b E).val x=(w b)⁻¹ :=
  ⟨_,along_homotopy c hc E H a x,transferred_val c hc H a b E x⟩

end ANNS.FlatMaps
