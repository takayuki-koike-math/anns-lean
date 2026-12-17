module

public import ANNS.ChapterIII.BundleHolSections
public import ANNS.ChapterIII.OpenRegularity

/-! # ANNS III.2.11. Sections over arbitrary open subsets, including the empty set -/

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

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {T : Opens X}

def extend (f : ∀ y : T, V y.val) (z : X) : V z :=
  if h : z ∈ T then f ⟨z,h⟩ else 0

omit [∀ x, Module ℂ (V x)] in
theorem extend_eq (f : ∀ y : T, V y.val) (y : T) : extend f y.val = f y := by
  rw [extend,dite_eq_left y.property]

/-- Literal definition of a section over T, using the complex atlas of T. -/
def IsSection (T : Opens X) (f : ∀ y : T, V y.val) : Prop :=
  (A.openAtlas T).Regular P.total (fun y ↦ ⟨y.val,f y⟩)

theorem section_iff (f : ∀ y : T, V y.val) :
    P.IsSection T f ↔ ∀ x ∈ T, P.Good (extend f) x := by
  have ht (p : T) :
      (A.openAtlas T).RegularAt P.total (fun y ↦ ⟨y.val,f y⟩) p ↔ P.Good (extend f) p.val :=
    Atlas.regular_open (A := A) (B := P.total) (p := p)
      (s := fun y ↦ ⟨y.val,f y⟩) (F := fun x ↦ (⟨x,extend f x⟩ : TotalSpace (H r) V))
      fun y ↦ congrArg (fun t ↦ (⟨y.val,t⟩ : TotalSpace (H r) V)) (extend_eq f y)
  exact ⟨fun h x hx ↦ (ht ⟨x,hx⟩).mp (h _),fun h y ↦ (ht y).mpr (h _ y.property)⟩

def ofSection {f : ∀ y : T, V y.val} (h : P.IsSection T f) : sec P.sheaf T :=
  P.predicate.sectionOf _ ((P.section_iff f).mp h)

theorem ev_ofSection {f : ∀ y : T, V y.val} (h : P.IsSection T f) (y : T) :
    P.predicate.ev (P.ofSection h) y = f y := extend_eq f y

theorem ev_section (s : sec P.sheaf T) : P.IsSection T (P.predicate.ev s) :=
  (P.section_iff _).mpr (BundleSections.Regular.local_of_section P.locality s _
    (fun y ↦ (extend_eq (P.predicate.ev s) y).symm))

def sectionsEquiv (T : Opens X) :
    sec P.sheaf T ≃ {f : ∀ y : T, V y.val // P.IsSection T f} where
  toFun s := ⟨_,P.ev_section s⟩
  invFun f := P.ofSection f.property
  left_inv s := P.predicate.ext (fun y ↦ P.ev_ofSection (P.ev_section s) y)
  right_inv f := Subtype.ext (funext fun y ↦ P.ev_ofSection f.property y)

theorem sectionsEquiv_restrict {D : Opens X} (h : D ≤ T) (s : sec P.sheaf T) (y : D) :
    (P.sectionsEquiv D (P.predicate.restrict h s)).val y =
      (P.sectionsEquiv T s).val ⟨y.val,h y.property⟩ := rfl

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
