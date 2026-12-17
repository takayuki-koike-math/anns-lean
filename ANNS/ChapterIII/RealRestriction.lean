module

public import ANNS.ChapterIII.RealDeRham

/-! # ANNS III.2.22. Restriction and functoriality of the real complex -/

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

def realRes (k : ℕ) (e : T ≤ U) : P.RealForms U k →ₗ[ℝ] P.RealForms T k where
  toFun u :=
    ⟨fun a ↦ u.val ⟨a.val,a.property.trans e⟩,
      fun a b ha hb h ↦ u.property.1 a b (ha.trans e) (hb.trans e) h,
      fun a ↦ u.property.2 ⟨a.val,a.property.trans e⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realRes_apply (e : T ≤ U) (v : P.RealForms U k) (a : P.Inside T) :
    (P.realRes k e v).val a = v.val ⟨a.val,a.property.trans e⟩ := rfl

theorem realRes_self (v : P.RealForms U k) : P.realRes k le_rfl v = v := rfl

theorem realRes_comp (f : R ≤ T) (e : T ≤ U) (v : P.RealForms U k) :
    P.realRes k f (P.realRes k e v) = P.realRes k (f.trans e) v := rfl

theorem realRes_d (e : T ≤ U) (v : P.RealForms U k) :
    P.realRes (k+1) e (P.realD U k v) = P.realD T k (P.realRes k e v) := rfl

def closedRes (k : ℕ) (e : T ≤ U) : P.ClosedReal U k →ₗ[ℝ] P.ClosedReal T k where
  toFun u := ⟨P.realRes k e u.val,by
    have h : P.realD U k u.val = 0 := u.property
    change P.realD T k _ = 0
    rw [← P.realRes_d,h,map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
