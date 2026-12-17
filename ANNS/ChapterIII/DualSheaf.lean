module

public import ANNS.ChapterIII.DualBundle

/-! # ANNS III.2.12–14. Pairing the holomorphic dual sheaf and evaluating the bidual. -/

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

namespace Dual

abbrev apply (x : X) (a : Module.Dual ℂ (V x)) (v : V x) : ℂ := a v

def paired (i : P.I) :
    Paired P.predicate (bundle P).data.predicate (apply (V := V)) (P.U i) r where
  e := P.basis i
  f := (bundle P).data.basis i
  eval_eq _ hi := pairing P (i := i) hi

def reversed (i : P.I) :
    Paired (bundle P).data.predicate P.predicate (fun z v a ↦ apply (V := V) z a v) (P.U i) r where
  e := (bundle P).data.basis i
  f := P.basis i
  eval_eq _ hi v a := (dotProduct_comm _ _).trans (pairing P (i := i) hi a v)

def family :
    Duality P.predicate (bundle P).data.predicate (apply (V := V)) where
  patch x := P.U (P.cover x).choose
  mem x := (P.cover x).choose_spec
  rank _ := r
  basis x := paired P (P.cover x).choose

def reverse :
    Duality (bundle P).data.predicate P.predicate (fun z v a ↦ apply (V := V) z a v) where
  patch x := P.U (P.cover x).choose
  mem x := (P.cover x).choose_spec
  rank _ := r
  basis x := reversed P (P.cover x).choose

def iso : (bundle P).sheaf ≅ InternalHom.dual P.sheaf := (family P).iso

theorem iso_apply {U T : Opens X} (a : sec (bundle P).sheaf U)
    (h : T ≤ U) (v : sec P.sheaf T) (y : T) :
    atPoint A.functions y (InternalHom.eval ((iso P).hom.val.app (Opposite.op U) a) h v) =
      apply (V := V) y.val ((bundle P).data.predicate.ev a ⟨y.val,h y.property⟩) (P.predicate.ev v y) :=
  (family P).iso_apply a h v y

def bidual : P.sheaf ≅ (bundle (bundle P).data).sheaf :=
  (reverse P).iso ≪≫ (iso (bundle P).data).symm

end Dual

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
