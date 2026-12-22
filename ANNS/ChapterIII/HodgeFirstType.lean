module

public import ANNS.ChapterIII.FlatHodgeFiltration

/-! # ANNS III.2.126. The lowest remaining type of a closed form is Dolbeault closed -/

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

theorem first_type {v : P.MixedForm ⊤} (hv : v ∈ step P k l) :
    ∃ y w : P.MixedForm ⊤, P.ofDegree l (k-l) y.val ∧ w ∈ step P k (l+1) ∧ v = y + w := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨p,q,hk,hl,ht⟩ := h
    by_cases e : p=l
    · subst p
      refine ⟨v,0,?_,Submodule.zero_mem _,(add_zero _).symm⟩
      rwa [show k-l=q by omega]
    · exact ⟨0,v,fun _ _ _ ↦ Submodule.zero_mem _,step_mem ht hk (by omega),(zero_add _).symm⟩
  | zero =>
    exact ⟨0,0,fun _ _ _ ↦ Submodule.zero_mem _,Submodule.zero_mem _,(zero_add _).symm⟩
  | add _ _ _ _ g₁ g₂ =>
    obtain ⟨a,b,ha,hb,rfl⟩ := g₁
    obtain ⟨c,d,hc,hd,rfl⟩ := g₂
    exact ⟨a+c,b+d,fun s h j ↦ Submodule.add_mem _ (ha s h j) (hc s h j),
      Submodule.add_mem _ hb hd,add_add_add_comm _ _ _ _⟩
  | smul z _ _ g =>
    obtain ⟨a,b,ha,hb,rfl⟩ := g
    exact ⟨z • a,z • b,fun s h j ↦ Submodule.smul_mem _ _ (ha s h j),
      Submodule.smul_mem _ _ hb,smul_add _ _ _⟩

theorem step_pick_zero {w : P.MixedForm ⊤} (hw : w ∈ step P k (l+1))
    (q : ℕ) (a : P.Inside ⊤) (i : Fin r) : Bidegree.pick l q (w.val a i) = 0 := by
  induction hw using Submodule.span_induction with
  | mem v h =>
    obtain ⟨p,b,_,hp,ht⟩ := h
    exact pick_other (fun e ↦ (Nat.ne_of_lt hp) (congrArg Prod.fst e)) (ht a.val a.property i)
  | zero => exact map_zero (Bidegree.pick l q)
  | add y z _ _ hy hz =>
    change Bidegree.pick l q (y.val a i + z.val a i) = 0
    rw [map_add,hy,hz,zero_add]
  | smul c y _ hy =>
    change Bidegree.pick l q (c • y.val a i) = 0
    rw [map_smul,hy,smul_zero]

theorem first_closed {y w : P.MixedForm ⊤} (hy : P.ofDegree l q y.val)
    (hw : w ∈ step P k (l+1)) (hc : h.connection.D ⊤ (y+w) = 0) :
    anti P ⊤ y = 0 := by
  apply Subtype.ext
  funext a i
  rw [map_add] at hc
  have f := congrArg (fun z : P.MixedForm ⊤ ↦ Bidegree.pick l (q+1) (z.val a i)) hc
  rw [show h.connection.D ⊤ y = hol h ⊤ y + anti P ⊤ y by rw [mixed_decomposition,LinearMap.add_apply]] at f
  change Bidegree.pick l (q+1)
    ((hol h ⊤ y).val a i + (anti P ⊤ y).val a i + (h.connection.D ⊤ w).val a i) =
      Bidegree.pick l (q+1) (0 : Local a.val.domain) at f
  rw [map_add,map_add,pick_other (by simp) (hol_type h hy a.val a.property i),
    pick_self (anti_type hy a.val a.property i),
    step_pick_zero (step_differential h hw),map_zero,zero_add,add_zero] at f
  exact f

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
