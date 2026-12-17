module

public import ANNS.ChapterIII.FormChangeMap

/-! # ANNS III.2.22. Two chain rules for changing either chart of a pullback -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable {B : Atlas Y} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation B W s)
    {F : Y ⟶ X} (hF : B.Regular A F) {y : Y}

namespace Display

variable {P Q} (a a' : Q.Display) (b b' : P.Display)

include hF in
theorem along_right (ha : y ∈ a.base) (hb : F y ∈ b.base) (hb' : F y ∈ b'.base) :
    Jacobian.hol (along F a b') (a.e y) =
      Jacobian.hol (b.coords b') (b.e (F y)) * Jacobian.hol (along F a b) (a.e y) := by
  have he : along F a b' =ᶠ[𝓝 (a.e y)] b.coords b' ∘ along F a b := by
    have hu := a.e.continuousAt_symm (a.to_domain ha).1
    have hh : F (a.e.symm (a.e y)) ∈ b.e.source := by
      rw [a.e.left_inv (a.source ha)]; exact b.source hb
    filter_upwards [(hF.continuous.continuousAt.comp hu).eventually
      (b.e.open_source.eventually_mem hh)] with z hz
    exact congrArg b'.e (b.e.left_inv hz).symm
  have hg : DifferentiableAt ℂ (b.coords b') (along F a b (a.e y)) := by
    rw [along_value a b F ha]
    apply AnalyticAt.differentiableAt
    apply b.analytic (b.to_domain hb)
    rw [b.e.left_inv (b.source hb)]
    exact Atlas.good_chart b'.admitted (b'.source hb')
  have hj := Jacobian.hol_comp hg (along_at hF a b ha hb).differentiableAt
  rw [along_value a b F ha] at hj
  rw [← hj,Jacobian.hol,Jacobian.hol,he.fderiv_eq]

include hF in
theorem along_left (ha : y ∈ a.base) (ha' : y ∈ a'.base) (hb : F y ∈ b.base) :
    Jacobian.hol (along F a b) (a.e y) =
      Jacobian.hol (along F a' b) (a'.e y) * Jacobian.hol (a.coords a') (a.e y) := by
  have hh : a.e.symm (a.e y) ∈ a'.e.source := by
    rw [a.e.left_inv (a.source ha)]; exact a'.source ha'
  have he : along F a b =ᶠ[𝓝 (a.e y)] along F a' b ∘ a.coords a' := by
    filter_upwards [(a.e.continuousAt_symm (a.to_domain ha).1).eventually
      (a'.e.open_source.eventually_mem hh)] with z hz
    exact congrArg (b.e ∘ F) (a'.e.left_inv hz).symm
  have hf : DifferentiableAt ℂ (a.coords a') (a.e y) :=
    (a.analytic (a.to_domain ha) (Atlas.good_chart a'.admitted hh)).differentiableAt
  have ev : a.coords a' (a.e y) = a'.e y := congrArg a'.e (a.e.left_inv (a.source ha))
  have hg : DifferentiableAt ℂ (along F a' b) (a.coords a' (a.e y)) :=
    ev.symm ▸ (along_at hF a' b ha' hb).differentiableAt
  have hj := Jacobian.hol_comp hg hf
  rw [ev] at hj
  rw [← hj,Jacobian.hol,Jacobian.hol,he.fderiv_eq]

end Display


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
