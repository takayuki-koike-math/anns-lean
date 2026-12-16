module

public import ANNS.ChapterII.PointFiberFunctor
public import ANNS.ChapterII.PointFiberCoordinates
public import ANNS.ChapterII.BundleSheafEquivalence

/-! # ANNS II.3.98, II.3.107, II.3.110. The fiber of the sheaf of sections is the given vector space, by actual evaluation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame Twist.LocalCoordinates BundleSections
open scoped Classical
variable {T : TopCat.{0}} {B : Functions T} {U D : Opens T}
    {V : T → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : T → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {P : Regular B V} {Q : Regular B W}
attribute [local instance] fiberModule

variable {I : Type} [Fintype I] (e : BasisChart P U I) {x : T}

def readEquiv (h : x ∈ U) : V x ≃ₗ[ℂ] (I → ℂ) :=
  { e.read x with
    invFun := e.write x
    left_inv := e.left x h
    right_inv := e.right x h }

def inChart (h : x ∈ U) : fiber B.object x P.sheaf ≃ₗ[ℂ] V x :=
  (coordinates (ofPoint (S := B.object) x) e.chart h).trans (readEquiv e h).symm

theorem inChart_germ (h : x ∈ U) (hd : x ∈ D) (a : sec P.sheaf D) :
    inChart e h (Submodule.Quotient.mk (germ P.sheaf hd a)) = P.ev a ⟨x,hd⟩ := by
  let k : D ⊓ U ≤ D := inf_le_left
  have hw : x ∈ D ⊓ U := ⟨hd,h⟩
  rw [← germ_res k a hw,inChart,LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq]
  funext i
  refine (coordinates_germ (ofPoint (S := B.object) x) e.chart h
    inf_le_right hw (resM k a) i).trans ?_
  exact B.value_point ⟨x,hw⟩ (e.readSection inf_le_right (resM k a) i)

theorem exists_evaluation (hp : Framed P) (x : T) :
    ∃ l : fiber B.object x P.sheaf ≃ₗ[ℂ] V x, ∀ (D : Opens T) (hd : x ∈ D) (a : sec P.sheaf D),
      l (Submodule.Quotient.mk (germ P.sheaf hd a)) = P.ev a ⟨x,hd⟩ := by
  obtain ⟨U,h,I,hI,⟨e⟩⟩ := hp x
  let := Fintype.ofFinite I
  exact ⟨inChart e h,fun _ hd a ↦ inChart_germ e h hd a⟩

def evaluation (hp : Framed P) (x : T) : fiber B.object x P.sheaf ≃ₗ[ℂ] V x :=
  (exists_evaluation hp x).choose

theorem evaluation_germ (hp : Framed P) (hd : x ∈ D) (a : sec P.sheaf D) :
    evaluation hp x (Submodule.Quotient.mk (germ P.sheaf hd a)) = P.ev a ⟨x,hd⟩ :=
  (exists_evaluation hp x).choose_spec D hd a

end ANNS.ChapterII.Ringed.PointFiber
