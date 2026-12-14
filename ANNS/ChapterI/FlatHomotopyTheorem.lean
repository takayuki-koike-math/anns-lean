module

public import ANNS.ChapterI.FlatHomotopyTransfer

/-! # I.8.42. Homotopy invariance with the specified flat transport on arbitrary manifolds. -/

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

theorem transferred_equal (hH : ContMDiff L K ∞ H) (p : ℕ) :
    (transferred c hc H a a E).onTop hc (c.pullback_isFlat _ hc) A D
      (hH.comp (smooth_slice a)) p=
    (transferred c hc H a b E).onTop hc (c.pullback_isFlat _ hc) A D
      (hH.comp (smooth_slice b)) p := by
  let d := c.pullback H
  let hd := c.pullback_isFlat H hc
  let P := vertical d hd E a
  let C := (SmoothBundle.nonempty_adaptedCenters (E:=ℝ × E)
    (Fin r → ℂ) (d.NativeFiber (F:=Fin r → ℂ) hd)).some
  have he := slices_eq P (d.pullback_isFlat _ hd) hd D C a b p
  have h := congrArg (fun l ↦ LinearMap.comp l ((canonical c hc H).onTop hc hd A C hH p)) he
  rw [Along.onTop_comp,Along.onTop_comp] at h
  exact h

/-- The comparison acts on the de Rham quotients of the real tangent-form
complexes. The coefficient map is separately applied after the second pullback. -/
theorem homotopy_formula (hH : ContMDiff L K ∞ H) (p : ℕ) :
    (canonical c hc (H.comp (slice M a))).onTop hc (c.pullback_isFlat _ hc)
      A D (hH.comp (smooth_slice a)) p =
    ((inverseTransport c hc H a b E).onTop (c.pullback_isFlat _ hc) (c.pullback_isFlat _ hc)
      B D contMDiff_id p).comp
      ((canonical c hc (H.comp (slice M b))).onTop hc (c.pullback_isFlat _ hc)
        A B (hH.comp (smooth_slice b)) p) := by
  have he := transferred_equal c hc H a b A D hH p
  rw [transferred_start] at he
  exact he.trans ((transferred c hc H a b E).factor_through_bundle hc
    (c.pullback_isFlat _ hc) A D (hH.comp (smooth_slice b)) B p).symm

end ANNS.FlatMaps
