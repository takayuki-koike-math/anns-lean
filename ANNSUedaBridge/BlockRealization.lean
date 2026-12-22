module

public import ANNSUedaBridge.BlockSeries

/-! # ANNS IV.3.4. Independent prescription of infinitely many compatible coefficients -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem


variable {G : Type} [AddCommGroup G] [Module ℂ G] {W : ℕ → Type}
    [∀ n,AddCommGroup (W n)] [∀ n, Module ℂ (W n)]

namespace JetChart
open LinearTube.PowerGerm
variable {r : ℕ} (D : JetChart C G (Block r)) (hr : 0 < r)
  (f : G →ₗ[ℂ] (ℕ → ℂ)) (hf : ∀ μ x,D.read μ x = trim r μ (f x))

variable [T2Space X] (hc : ReducedAnalyticCurve C) (hK : IsCompact C)
include hr hf hc hK

theorem series_bijective : Bijective (D.series hr) := by
  constructor
  · intro x y h
    apply D.determined hc hK
    intro n
    rw [← D.trim_series hr f hf,← D.trim_series hr f hf,h]
  intro a
  have realize (n : ℕ) : ∃ x : G,∀ i ≤ n,D.read i x = trim r i a := by
    obtain ⟨x,hx⟩ := D.full n (trim r n a)
    rw [hf] at hx
    refine ⟨x,fun i hi => ?_⟩
    rw [hf]
    funext j
    exact congrFun hx ⟨j.val,(retained hr n j.val).mpr
      (((retained hr i j.val).mp j.isLt).trans hi)⟩
  obtain ⟨y,hy⟩ := D.realize hc hK _ realize
  refine ⟨y,funext fun j => ?_⟩
  rw [D.series_value,hy]
  rfl

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
