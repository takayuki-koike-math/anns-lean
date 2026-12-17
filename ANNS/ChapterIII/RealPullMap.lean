module

public import ANNS.ChapterIII.PullRealField

/-! # ANNS III.2.22. Linear pullback of real differential forms in every degree -/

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

open Comparison.BaseMap PullForms

def pullValue (v : P.RealForms U k) : Q.RealForms (pre F U) k :=
  (isField hF v Q).assemble.exists.choose

theorem pullValue_at (v : P.RealForms U k) (a : Q.Display) (ha : y ∈ a.base) (hy : y ∈ pre F U) :
    realAt (P.pullValue Q hF v) a y = values v Q F a y :=
  (isField hF v Q).assemble.exists.choose_spec a y ha hy

theorem at_add {P : Presentation A V r} (u v : P.RealForms U k) (a : P.Display) (x : X) :
    realAt (u+v) a x = realAt u a x + realAt v a x :=
  map_add (evaluate (a.cut U).domain (a.e x)) _ _

theorem at_smul {P : Presentation A V r} (c : ℝ) (u : P.RealForms U k) (a : P.Display) (x : X) :
    realAt (c • u) a x = c • realAt u a x :=
  (evaluate (a.cut U).domain (a.e x)).map_smul_of_tower c _

def pullReal (U : Opens X) (k : ℕ) :
    P.RealForms U k →ₗ[ℝ] Q.RealForms (pre F U) k where
  toFun := P.pullValue Q hF
  map_add' v w := by
    apply real_ext
    intro a y ha hy
    rw [at_add,P.pullValue_at Q hF _ a ha hy,P.pullValue_at Q hF _ a ha hy,
      P.pullValue_at Q hF _ a ha hy]
    simp only [values,through,at_add,map_add]
  map_smul' c v := by
    apply real_ext
    intro a y ha hy
    rw [RingHom.id_apply,at_smul,P.pullValue_at Q hF _ a ha hy,P.pullValue_at Q hF _ a ha hy]
    simp only [values,through,at_smul]
    exact AlgHom.map_smul_of_tower _ _ _

theorem pullReal_at (v : P.RealForms U k) (a : Q.Display) (b : P.Display)
    (ha : y ∈ a.base) (hb : F y ∈ b.base) (hu : F y ∈ U) :
    realAt (P.pullReal Q hF U k v) a y =
      Bidegree.back (Jacobian.hol (Display.along F a b) (a.e y)) (realAt v b (F y)) :=
  (P.pullValue_at Q hF v a ha hu).trans (values_eq hF v a b ha hb hu)


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
