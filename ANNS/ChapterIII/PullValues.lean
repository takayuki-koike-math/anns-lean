module

public import ANNS.ChapterIII.FormChangeChain
public import ANNS.ChapterIII.RealAssembly

/-! # ANNS III.2.22. Pointwise pullback and its independence of target coordinates -/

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

namespace PullForms

open Display

variable {P Q} (v : P.RealForms U k)

def through (F : Y ⟶ X) (a : Q.Display) (b : P.Display) (y : Y) :=
  Bidegree.back (Jacobian.hol (along F a b) (a.e y)) (realAt v b (F y))

include hF in
theorem through_le (a : Q.Display) (b c : P.Display) (e : b.base ≤ c.base)
    (ha : y ∈ a.base) (hb : F y ∈ b.base) (hu : F y ∈ U) :
    through v F a b y = through v F a c y := by
  rw [through,through,realAt_coords v _ _ e hb hu,along_right hF a b c ha hb (e hb),
    back_mul]

include hF in
theorem through_eq (a : Q.Display) (b c : P.Display)
    (ha : y ∈ a.base) (hb : F y ∈ b.base) (hc : F y ∈ c.base) (hu : F y ∈ U) :
    through v F a b y = through v F a c y :=
  (through_le hF v a (b.cut c.base) b (b.cut_le _) ha ⟨hb,hc⟩ hu).symm.trans
    (through_le hF v a (b.cut c.base) c (b.cut_in _) ha ⟨hb,hc⟩ hu)

def values (Q : Presentation B W s) (F : Y ⟶ X) : Q.RealValues := fun a y ↦
  through v F a (P.displays_cover (F y)).choose y

include hF in
theorem values_eq (a : Q.Display) (b : P.Display) (ha : y ∈ a.base)
    (hb : F y ∈ b.base) (hu : F y ∈ U) :
    values v Q F a y = through v F a b y :=
  through_eq hF v a _ b ha (P.displays_cover (F y)).choose_spec hb hu

include hF in
theorem values_change (a c : Q.Display) (e : a.base ≤ c.base) (ha : y ∈ a.base) :
    values v Q F a y = Bidegree.back (Jacobian.hol (a.coords c) (a.e y))
      (values v Q F c y) := by
  simp only [values,through,along_left hF a c _ ha (e ha) (P.displays_cover (F y)).choose_spec,
    back_mul]

end PullForms


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
