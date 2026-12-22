module

public import ANNSUedaBridge.GlobalFormalCoefficients

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The projective topology from the actual restriction maps -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
open JetSystem
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
namespace GlobalSections

open Line.GlobalJet
variable (C)


/-- Finite global jets carry the canonical vector topology. -/
@[instance_reducible] def jetSpace (n : ℕ) := moduleTopology ℂ (Thick C n)

def tower : Completion C →ₗ[ℂ] (∀ n, Thick C n) :=
  LinearMap.pi (level C)

@[instance_reducible] def projective : TopologicalSpace (Completion C) :=
  let _ : ∀ n,TopologicalSpace (Thick C n) := jetSpace C
  .induced (tower C) inferInstance

theorem projective_iff {Y : Type} [TopologicalSpace Y] (f : Y → Completion C) :
    let _ : ∀ n,TopologicalSpace (Thick C n) := jetSpace C
    let _ := projective C
    Continuous f ↔ ∀ n,Continuous fun y => level C n (f y) := by
  let _ : ∀ n,TopologicalSpace (Thick C n) := jetSpace C
  let _ := projective C
  have e : IsInducing (tower C) := ⟨rfl⟩
  exact e.continuous_iff.trans continuous_pi_iff

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
