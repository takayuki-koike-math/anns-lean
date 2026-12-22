module

public import ANNSUedaBridge.CoordinateRealization
public import ANNSUedaBridge.PeriodicJets

/-! # ANNS IV.3.4. Reading the compatible blocks as one formal series -/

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

def series (hr : 0 < r) : (completed C).HOne →ₗ[ℂ] (ℕ → ℂ) :=
  LinearMap.pi fun i => (LinearMap.proj
    (⟨i,(retained hr (r*i) i).mpr le_rfl⟩ : Fin (r*i/r+1))).comp (D.coordinate (r*i))

theorem series_value (i : ℕ) (u : (completed C).HOne) :
    D.series hr u i = D.coordinate (r*i) u ⟨i,(retained hr (r*i) i).mpr le_rfl⟩ := rfl

include hf

theorem series_formal (x : G) : D.series hr (D.formal x) = f x := by
  funext i
  rw [D.series_value,D.coordinate_formal,hf]
  rfl

include hr in
theorem trim_series (u : (completed C).HOne) (μ : ℕ) :
    trim r μ (D.series hr u) = D.coordinate μ u := by
  obtain ⟨x,hx⟩ := D.represent μ u
  funext i
  change D.series hr u i.val = _
  rw [D.series_value,hx _ ((retained hr μ i.val).mp i.isLt),hx μ le_rfl,hf,hf]
  rfl

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
