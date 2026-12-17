module

public import ANNS.ChapterIII.RealPullDifferential

/-! # ANNS III.2.22. Pullback on closed forms and on the quotient by exact forms -/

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

open Comparison.BaseMap

def pullCycle (U : Opens X) (k : ℕ) :
    P.ClosedReal U k →ₗ[ℝ] Q.ClosedReal (pre F U) k where
  toFun v := ⟨P.pullReal Q hF U k v.val,by
    have hv : P.realD U k v.val = 0 := v.property
    change Q.realD (pre F U) k _ = 0
    rw [← P.pullReal_d,hv,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem pullCycle_d (v : P.RealForms U k) :
    P.pullCycle Q hF U (k+1) (P.closedD U k v) =
      Q.closedD (pre F U) k (P.pullReal Q hF U k v) :=
  Subtype.ext (P.pullReal_d Q hF v)

theorem pullCycle_exact (U : Opens X) (k : ℕ) :
    P.exactForms U k ≤ (Q.exactForms (pre F U) k).comap (P.pullCycle Q hF U k) := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(P.pullCycle_d Q hF v).symm⟩

def pullDR (U : Opens X) (k : ℕ) : P.DR U k →ₗ[ℝ] Q.DR (pre F U) k :=
  (P.exactForms U k).mapQ _ (P.pullCycle Q hF U k) (P.pullCycle_exact Q hF U k)

theorem pullDR_apply (v : P.ClosedReal U k) :
    P.pullDR Q hF U k (P.drClass U k v) =
      Q.drClass (pre F U) k (P.pullCycle Q hF U k v) := rfl


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
