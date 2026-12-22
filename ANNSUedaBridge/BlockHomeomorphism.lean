module

public import ANNSUedaBridge.BlockRealization
public import ANNSUedaBridge.CoordinateTopology

/-! # ANNS IV.3.4. The product topology on the formal series -/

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

variable [T2Space X]

def seriesIso (hr : 0 < r) (f : G →ₗ[ℂ] (ℕ → ℂ)) (hf : ∀ μ x,D.read μ x = trim r μ (f x))
    (hc : ReducedAnalyticCurve C) (hK : IsCompact C) :
    let _ := projectiveUniform hc hK
    (completed C).HOne ≃L[ℂ] (ℕ → ℂ) := by
  let _ := projectiveUniform hc hK
  let g := LinearEquiv.ofBijective (D.series hr) (D.series_bijective hr f hf hc hK)
  refine { g with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_pi
    intro i
    exact (continuous_apply (⟨i,(retained hr (r*i) i).mpr le_rfl⟩ :
      Fin (r*i/r+1))).comp ((D.continuous_iff hc hK id).mp continuous_id (r*i))
  · apply (D.continuous_iff hc hK g.symm).mpr
    intro n
    refine (trim r n).continuous.congr fun a => ?_
    exact (congrArg (trim r n) (g.apply_symm_apply a).symm).trans
      (D.trim_series hr f hf (g.symm a) n)

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
