module

public import ANNS.ChapterIII.KodairaDirections

/-! # ANNS III.2.136. Vanishing of directional derivatives through a map and regular projective ratios -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open ProjectiveAtlas
variable {L} (σ : H (n+1) →ₗ[ℂ] Global L) {F : X → Space n}

theorem vanishing_along {Y : Type} [TopologicalSpace Y] {B : Atlas Y} {G : X → Y}
    (h : A.RegularAt B G x) (v : H (A.chart x).dim)
    (hv : (A.chart x).deriv (B.chart (G x)) G x v = 0)
    {f : Y → ℂ} (hf : B.Good f (G x)) :
    HasDerivAt ((f ∘ G) ∘ (tangentCurve A x v).fn) 0 (0:ℂ) := by
  let a := A.chart x
  let b := B.chart (G x)
  let c := tangentCurve A x v
  have hc : Tendsto c.fn (𝓝 0) (𝓝 x) := by
    have h' := c.continuous.tendsto
    rwa [c.zero] at h'
  have hu : AnalyticAt ℂ (a.coord b G) (a.e x) := h.2
  have hw : AnalyticAt ℂ (f ∘ b.e.symm) (b.e (G x)) := hf
  have ht : HasDerivAt (b.e ∘ G ∘ c.fn) 0 (0:ℂ) := by
    have hd := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_deriv A x v) (line_zero A x v).symm
    rw [Chart.deriv] at hv
    exact hv ▸ hd
  have he : b.e (G x) = (b.e ∘ G ∘ c.fn) 0 := by simp only [Function.comp_apply,c.zero]
  have hd := hw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht he
  rw [map_zero] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(h.1.tendsto.comp hc).eventually (b.e.eventually_left_inverse (B.mem _))]
    with z hz
  exact congrArg f hz.symm

def ratio (i : Fin (n+1)) (w : H (n+1)) (p : Space n) : ℂ :=
  normalized (lead (pivot i)) p ⬝ᵥ w

theorem ratio_good {p : Space n} {i : Fin (n+1)}
    (hp : p ∈ Tautological.window (pivot i)) (w : H (n+1)) :
    (ProjectiveAtlas.standard n).Good (ratio i w) p :=
  (Tautological.good_normalized (basis n) (pivot i) hp).postcomp
    (((row n).toLinearMap.flip w).toContinuousLinearMap.analyticAt _)

theorem ratio_mk {u : H (n+1)} (hu : u ≠ 0) (i : Fin (n+1)) (w : H (n+1)) :
    ratio i w (Projectivization.mk ℂ u hu) = (u i)⁻¹ * (u ⬝ᵥ w) := by
  rw [ratio,normalized_mk,smul_dotProduct]
  rfl

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
