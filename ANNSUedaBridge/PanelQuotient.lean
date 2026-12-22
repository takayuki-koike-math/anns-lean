module

public import ANNSUedaBridge.SteinUniform

/-! # ANNS IV.1.41. Čech quotient on a stage and the induced maps to derived cohomology. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
open scoped Panels Functions
variable (D : Panels C)

open scoped QuotientGroup

abbrev boundaries := D.boundary.toLinearMap.range

/-- Čech H¹ with its quotient topology. We keep the possibly
nonclosed range of the differential. -/
abbrev Cohom := D.cycles ⧸ D.boundaries

abbrev toCohom : D.cycles →ₗ[ℂ] D.Cohom := D.boundaries.mkQ

theorem toCohom_zero (v : D.cycles) :
    D.toCohom v = 0 ↔ D.onWhole v = 0 := by
  rw [D.onWhole_zero]
  exact Submodule.Quotient.mk_eq_zero _

def germ : D.Cohom →ₗ[ℂ] (convergent C).HOne :=
  D.boundaries.liftQ D.toGerm (by
    rintro _ ⟨b,rfl⟩
    exact D.boundary_zero b)

theorem germ_apply (u : D.cycles) : D.germ (D.toCohom u) = D.toGerm u := rfl

theorem germ_continuous :
    let _ := Families.natural C
    Continuous D.germ := by
  let _ := Families.natural C
  apply D.boundaries.isQuotientMap_mkQ.continuous_iff.mpr
  exact Families.continuous_map (id : Panels C → Panels C) D

def comparison : D.Cohom →ₗ[ℂ] (convergent (D.whole : Set X)).HOne :=
  D.boundaries.liftQ D.onWhole D.ker_onWhole.ge

theorem comparison_apply (u : D.cycles) : D.comparison (D.toCohom u) = D.onWhole u := rfl

theorem comparison_injective : Injective D.comparison := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v
  obtain ⟨u,rfl⟩ := D.boundaries.mkQ_surjective v
  exact (D.toCohom_zero u).mpr

end Panels

end
end ANNS.ChapterIV.JetTopology
