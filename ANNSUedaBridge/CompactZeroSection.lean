module

public import ANNSUedaBridge.DiscCofinality

/-! # ANNS IV.6.14. Compactness of the zero section in the bundle topology. -/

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
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

omit [T2Space X] [SecondCountableTopology X] in
theorem zero_insertion (i : P.I) (x : X) :
    Line.insert P 0 i x 0 = (⟨x,0⟩ : Total V) := by
  have t : (fun _ : Fin 1 => phaseOf ((0 : P.I → Torus) i) * 0) = (0 : H 1) := by
    funext _; exact mul_zero _
  unfold Line.insert
  rw [t,map_zero]

omit [T2Space X] [SecondCountableTopology X] in
include P in
theorem center_continuous : Continuous (fun x : X => (⟨x,0⟩ : Total V)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := P.cover x
  have c : Continuous (fun y : X => (y,(0 : ℂ))) := continuous_id.prodMk continuous_const
  have e : (fun y : X => (⟨y,0⟩ : Total V)) = fun y : X => Line.insert P 0 i y 0 :=
    funext fun y => (zero_insertion P i y).symm
  rw [e]
  exact (continuous_insertion P 0 hi).comp (f:=fun y : X => (y,(0:ℂ))) (x:=x) c.continuousAt

omit [T2Space X] [SecondCountableTopology X] in
include P in
theorem center_compact [CompactSpace X] : IsCompact (center V) := by
  have e : center V = range (fun x : X => (⟨x,0⟩ : Total V)) := by
    ext z
    rcases z with ⟨x,v⟩
    constructor
    · intro hv
      change v = 0 at hv
      exact ⟨x,by rw [hv]⟩
    rintro ⟨y,e⟩
    rw [← e]
    rfl
  rw [e]
  exact isCompact_range (center_continuous P)

end LinearTube
end
end ANNS.ChapterIV.JetTopology
