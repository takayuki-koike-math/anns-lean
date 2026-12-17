module

public import ANNS.ChapterIII.IntrinsicLeibniz
public import ANNS.ChapterIII.SectionDolbeault

/-! # ANNS III.2.19. Actual smooth sections and zero-forms in bundle charts. -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

/-- Existence of smooth coefficient functions on the chart domain in every
frame. The values of the dependent function lie in the original fibers. -/
def IsSmoothSection (U : Opens X) (f : ∀ y : U, V y.val) : Prop :=
  ∀ a : P.Inside U, ∃ u : Sections a.val.domain r,
    ∀ (x : X) (hx : x ∈ a.val.base) (i : Fin r),
      (u i).val (a.val.e x) = a.val.frame.read x (f ⟨x,a.property hx⟩) i

abbrev SmoothSection (U : Opens X) :=
  {f : ∀ y : U, V y.val // P.IsSmoothSection U f}

def Represents (f : ∀ y : U, V y.val) (v : P.Form U 0 0) : Prop :=
  ∀ (a : P.Display) (x : X) (_ : x ∈ a.base) (hu : x ∈ U) (i : Fin r),
    Form.point v a x i = unitForm a.dim (a.frame.read x (f ⟨x,hu⟩) i)

theorem smooth_to_form (f : P.SmoothSection U) : ∃! v, P.Represents f.val v := by
  choose u hu using f.property
  let v : P.Columns U := fun a ↦ sectionColumn a.val.domain r (u a)
  have he (a : P.Display) (ha : a.base ≤ U) (x : X) (hx : x ∈ a.base) (i : Fin r) :
      a.atPoint x (v ⟨a,ha⟩) i =
        unitForm a.dim (a.frame.read x (f.val ⟨x,ha hx⟩) i) := by
    change Bidegree.evaluate a.domain _ (scalar a.domain (u ⟨a,ha⟩ i)) = _
    rw [scalar_eval,hu ⟨a,ha⟩ x hx i]; rfl
  have hm : P.Matching v := by
    intro a b ha hb k
    apply a.ext
    intro x hx i
    rw [he a ha x hx,a.at_transform b k _ _ hx]
    apply (P.functionEncoding.transform a b _ hx (k hx) (f.val ⟨x,ha hx⟩) i).trans
    exact Finset.sum_congr rfl fun j _ ↦ by rw [he b hb x (k hx) j]; rfl
  let w : P.Form U 0 0 := ⟨v,hm,fun a ha i ↦ scalar_degree (u ⟨a,ha⟩ i)⟩
  have hw : P.Represents f.val w := fun a x hx hu i ↦
    he (a.cut U) _ x ⟨hx,hu⟩ i
  exact ⟨w,hw,fun z hz ↦ Form.point_ext fun a x hx hu i ↦
    (hz a x hx hu i).trans (hw a x hx hu i).symm⟩

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
