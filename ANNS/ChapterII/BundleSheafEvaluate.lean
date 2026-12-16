module

public import ANNS.ChapterII.BundleSheafMorphisms

/-! # ANNS II.3.108. Recover the fibre map of a sheaf morphism from any local basis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

variable {P : Regular B V} {Q : Regular B W}
open scoped Classical

variable {I : Type}
namespace BasisChart
variable (e : BasisChart P U I) (a : P.sheaf ⟶ Q.sheaf)

def fiber [Fintype I] (x : U) : V x.val →ₗ[ℂ] W x.val where
  toFun v := ∑ i, e.read x.val v i • Q.ev (a.val.app (op U) (e.basis le_rfl i)) x
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum,smul_smul]

theorem natural (k : D ≤ T) (s : sec P.sheaf T) (x : D) :
    Q.ev (a.val.app (op D) (resM k s)) x =
      Q.ev (a.val.app (op T) s) ⟨x.val,k x.property⟩ :=
  congrArg (fun z ↦ Q.ev z x) (PresheafOfModules.naturality_apply a.val (homOfLE k).op s)

variable [Fintype I]

theorem fiber_subopen (h : T ≤ U) (s : sec P.sheaf T) (x : T) :
    Q.ev (a.val.app (op T) s) x = e.fiber a ⟨x.val,h x.property⟩ (P.ev s x) := by
  conv => lhs; rw [← e.expansion h s,map_sum,Q.ev_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  change Q.ev (a.val.app (op T) (_ • _)) x = _
  rw [map_smul,Q.ev_smul]
  exact congrArg (fun z ↦ (e.readMap h s i).val x • z)
    (natural a h (e.basis le_rfl i) x)

theorem fiber_apply (s : sec P.sheaf T) (x : T) (hx : x.val ∈ U) :
    Q.ev (a.val.app (op T) s) x = e.fiber a ⟨x.val,hx⟩ (P.ev s x) := by
  let y : (T ⊓ U : Opens S) := ⟨x.val,x.property,hx⟩
  exact (natural a inf_le_left s y).symm.trans
    (e.fiber_subopen a inf_le_right (resM inf_le_left s) y)

end BasisChart

end ANNS.ChapterII.Ringed.BundleSections
