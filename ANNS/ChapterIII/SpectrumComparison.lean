module

public import ANNS.ChapterIII.LineHermitianSpectrum

/-! # ANNS III.2.109. Independence of the ordered curvature spectrum of both holomorphic frames -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

open Atlas.Pure

def eigenAt (G R : OneOne.Mat m) (j : ℕ) : ℝ :=
  if e : G.PosDef ∧ R.IsHermitian ∧ j < m then eigen e.1 e.2.1 ⟨j,e.2.2⟩ else 0

theorem eigenAt_change {l : ℕ} {c : OpenPartialHomeomorph X (H m)}
    {c' : OpenPartialHomeomorph X (H l)} (hc : A.Admits ⟨m,c⟩) (hd : A.Admits ⟨l,c'⟩)
    {z : H m} (hz : z ∈ c.target) (ht : c.symm z ∈ c'.source)
    {R : OneOne.Mat m} {R' : OneOne.Mat l} (hr : R.IsHermitian) (hr' : R'.IsHermitian)
    (hv : ppForm singleRow R =
      back (Jacobian.hol (c' ∘ c.symm) z) (ppForm singleRow R')) (j : ℕ) :
    eigenAt (baseEntries g c z) R j =
      eigenAt (baseEntries g c' (c' (c.symm z))) R' j := by
  have e₁ := dim_target hc hz b
  have e₂ := dim_target hd (c'.map_source ht) b
  subst m
  subst l
  have he : z ∈ (between c c').source := ⟨hz,ht⟩
  have hg := (baseEntries_valid g hc hz).1
  have hg' := (baseEntries_valid g hd (c'.map_source ht)).1
  by_cases hj : j < n
  · rw [eigenAt,eigenAt,dite_eq_left ⟨hg,hr,hj⟩,dite_eq_left ⟨hg',hr',hj⟩]
    rw [back_oneOne] at hv
    apply congrFun
    refine (eigen_change hg' hr' hg hr (B := Jacobian.hol (c' ∘ c.symm) z) ?_
      (ppForm_single_injective _ hv.symm)).symm
    rw [baseEntries_eq,baseEntries_eq,b.matrix_change g.val hc hd he]
    rfl
  simp [eigenAt,hj]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
