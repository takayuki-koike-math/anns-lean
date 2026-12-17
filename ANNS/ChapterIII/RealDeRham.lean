module

public import ANNS.ChapterIII.RealForms

/-! # ANNS III.2.21. The real de Rham differential and its square -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 330000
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

def realD (U : Opens X) (k : ℕ) : P.RealForms U k →ₗ[ℝ] P.RealForms U (k+1) where
  toFun u := ⟨(P.asBase u).exterior.val,(P.asBase u).exterior.change,fun a ↦ by
    have hu := u.property.2 a
    refine ⟨total_d hu.1,?_⟩
    exact (cbar_d _).trans (congrArg (d (direction a.val.domain)) hu.2)⟩
  map_add' u v := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' l u := Subtype.ext (funext fun a ↦
    (d (direction a.val.domain)).map_smul_of_tower l (u.val a))

theorem realD_apply (u : P.RealForms U k) (a : P.Inside U) :
    (P.realD U k u).val a = d (direction a.val.domain) (u.val a) := rfl

theorem realD_square (u : P.RealForms U k) :
    P.realD U (k+1) (P.realD U k u) = 0 :=
  Subtype.ext (funext fun a ↦ exterior_square (u.val a))

def ClosedReal (U : Opens X) (k : ℕ) := LinearMap.ker (P.realD U k)

instance closedGroup (U : Opens X) (k : ℕ) : AddCommGroup (P.ClosedReal U k) :=
  (P.ClosedReal U k).addCommGroup

instance closedModule (U : Opens X) (k : ℕ) : Module ℝ (P.ClosedReal U k) :=
  (P.ClosedReal U k).module

def closedD (U : Opens X) (k : ℕ) :
    P.RealForms U k →ₗ[ℝ] P.ClosedReal U (k+1) :=
  (P.realD U k).codRestrict _ (fun u ↦ LinearMap.mem_ker.mpr (P.realD_square u))

def exactForms (U : Opens X) : (k : ℕ) → Submodule ℝ (P.ClosedReal U k)
  | 0 => ⊥
  | k+1 => (P.closedD U k).range

def DR (U : Opens X) (k : ℕ) := P.ClosedReal U k ⧸ P.exactForms U k

instance drGroup (U : Opens X) (k : ℕ) : AddCommGroup (P.DR U k) :=
  Submodule.Quotient.addCommGroup (P.exactForms U k)

instance drModule (U : Opens X) (k : ℕ) : Module ℝ (P.DR U k) :=
  Submodule.Quotient.module (P.exactForms U k)

def drClass (U : Opens X) (k : ℕ) : P.ClosedReal U k →ₗ[ℝ] P.DR U k :=
  (P.exactForms U k).mkQ

theorem dr_surj (U : Opens X) (k : ℕ) : Function.Surjective (P.drClass U k) :=
  (P.exactForms U k).mkQ_surjective

theorem dr_equal_iff (u v : P.ClosedReal U (k+1)) :
    P.drClass U (k+1) u = P.drClass U (k+1) v ↔
      ∃ w : P.RealForms U k, P.closedD U k w = u - v :=
  Submodule.Quotient.eq (P.exactForms U (k+1))

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
