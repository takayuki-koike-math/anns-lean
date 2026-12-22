module

public import ANNSUedaBridge.GlobalTransitions

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Compatible global jets give arbitrary sequences of coefficients -/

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



namespace FunctionsZero
open TwistSections
variable {n : ℕ}
local notation "S₀" => Line.baseSpace (B := B)

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic GlobalSections
open scoped Manifold ContDiff
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] (e : SurfaceMatch P.total)

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

open scoped DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
variable (sp : d.Split)

variable [CompactSpace X]

def components (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (d : Dilation (center V))
    (hd : ∀ t y,d.act t y = LinearModel.scale t y) (sp : d.Split) :
    Completion (center V) →ₗ[ℂ] (∀ n, ↥(Global P u p n)) :=
  LinearMap.pi fun n => (LinearMap.proj (Fin.last n)).comp
    ((parts P u p h e d hd sp n).symm.toLinearMap.comp (level (center V) n))

theorem coordinate_eq (x : Completion (center V)) (N : ℕ) (i : Fin (N+1)) :
    (parts P u p h e d hd sp N).symm (level (center V) N x) i =
      components P u p h e d hd sp x i.val := by
  have t := discard P u h p e d hd sp (Nat.le_of_lt_succ i.isLt)
    (level (center V) N x) (Fin.last i.val)
  rw [level_down] at t
  exact t.symm

theorem components_bijective : Bijective (components P u p h e d hd sp) := by
  constructor
  · intro x y g
    apply level_ext
    intro n
    apply (parts P u p h e d hd sp n).symm.injective
    funext i
    rw [coordinate_eq,coordinate_eq,g]
  · intro v
    let a := fun n => parts P u p h e d hd sp n (fun i => v i.val)
    have w (m n : ℕ) (l : m ≤ n) : Line.GlobalJet.down (center V) l (a n) = a m := by
      apply (parts P u p h e d hd sp m).symm.injective
      funext i
      unfold a
      rw [discard P u h p e d hd sp l,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
      rfl
    obtain ⟨x,b⟩ := level_onto (center V) a w
    refine ⟨x,?_⟩
    funext n
    change (parts P u p h e d hd sp n).symm (level (center V) n x) (Fin.last n) = v n
    rw [b]
    exact congrFun ((parts P u p h e d hd sp n).symm_apply_apply (fun i => v i.val)) (Fin.last n)

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
