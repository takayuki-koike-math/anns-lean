module

public import ANNS.ChapterIII.UnitaryHodgeSymmetry
public import ANNS.ChapterIII.FlatDoubleLemma

/-! # ANNS III.2.126. Smooth twisted de Rham groups, with no incoming differential in degree zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 45000
set_option maxHeartbeats 300000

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

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

def cycles (k : ℕ) : Submodule ℂ (P.MixedForm ⊤) :=
  totalFormsE P ⊤ k ⊓ (u.metric.connection.D ⊤).ker

def source (P : Presentation A V r) : ℕ → Submodule ℂ (P.MixedForm ⊤)
  | 0 => ⊥
  | k+1 => totalFormsE P ⊤ k

def boundaries (k : ℕ) : Submodule ℂ (P.MixedForm ⊤) :=
  (source P k).map (u.metric.connection.D ⊤)

instance instCyclesGroup (k : ℕ) : AddCommGroup (cycles u k) := (cycles u k).addCommGroup
instance instCyclesModule (k : ℕ) : Module ℂ (cycles u k) := (cycles u k).module

def relations (k : ℕ) : Submodule ℂ (cycles u k) :=
  (boundaries u k).comap (cycles u k).subtype

def Group (k : ℕ) := ↥(cycles u k) ⧸ relations u k

instance instGroupAdd (k : ℕ) : AddCommGroup (Group u k) :=
  Submodule.Quotient.addCommGroup (relations u k)
instance instGroupMod (k : ℕ) : Module ℂ (Group u k) :=
  Submodule.Quotient.module (relations u k)

def toClass (k : ℕ) : cycles u k →ₗ[ℂ] Group u k := (relations u k).mkQ

theorem toClass_surjective (k : ℕ) : Function.Surjective (toClass u k) :=
  (relations u k).mkQ_surjective

theorem toClass_eq (v y : cycles u k) :
    toClass u k v = toClass u k y ↔ v.val - y.val ∈ boundaries u k :=
  Submodule.Quotient.eq (relations u k)

theorem toClass_zero (v : cycles u k) : toClass u k v = 0 ↔ v.val ∈ boundaries u k :=
  Submodule.Quotient.mk_eq_zero (relations u k)

theorem d_exact {v : P.MixedForm ⊤} (hv : v ∈ boundaries u k) :
    v ∈ LinearMap.range (u.metric.connection.D ⊤) := by
  obtain ⟨w,_,e⟩ := hv
  exact ⟨w,e⟩

theorem source_type {v : P.MixedForm ⊤} (hv : P.ofDegree p (q-1) v.val)
    (e : p+q=k) (h0 : q=0 → v=0) : v ∈ source P k := by
  by_cases hq : q = 0
  · rw [h0 hq]
    exact Submodule.zero_mem _
  cases k with
  | zero => omega
  | succ k => exact fun a i ↦ total_mem (hv a.val a.property i) (by omega)

theorem source_type' {v : P.MixedForm ⊤} (hv : P.ofDegree (p-1) q v.val)
    (e : p+q=k) (h0 : p=0 → v=0) : v ∈ source P k := by
  by_cases hp : p = 0
  · rw [h0 hp]
    exact Submodule.zero_mem _
  cases k with
  | zero => omega
  | succ k => exact fun a i ↦ total_mem (hv a.val a.property i) (by omega)

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
