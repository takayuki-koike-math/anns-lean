module

public import ANNS.ChapterIII.HomBundleSheaf

/-! # ANNS III.2.13. Local and global sections of Hom, including their action on smaller opens -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace HomBundle

variable {T U : Opens X}

abbrev value (a : sec (bundle P Q).sheaf U) (y : U) : V y.val →ₗ[ℂ] W y.val :=
  (bundle P Q).data.predicate.ev a y

def global : (P.sheaf ⟶ Q.sheaf) ≃ sec (bundle P Q).sheaf ⊤ :=
  (InternalHom.globals _ _).trans (RankDescent.localIso (iso P Q).symm ⊤).toEquiv

theorem global_apply (f : P.sheaf ⟶ Q.sheaf) (a : sec P.sheaf T) (y : T) :
    value P Q (global P Q f) ⟨y.val,trivial⟩ (P.predicate.ev a y) =
      Q.predicate.ev (f.val.app (Opposite.op T) a) y := by
  have he : (iso P Q).hom.val.app (Opposite.op ⊤) (global P Q f) =
      InternalHom.globals _ _ f :=
    (RankDescent.localIso (iso P Q) ⊤).apply_symm_apply _
  refine (iso_apply P Q (global P Q f) le_top a y).symm.trans ?_
  rw [he]
  rfl

theorem global_value (f : P.sheaf ⟶ Q.sheaf) (x : X) :
    value P Q (global P Q f) ⟨x,trivial⟩ = P.onFibers Q f x := by
  apply LinearMap.ext
  intro v
  obtain ⟨T,hx,a,ha⟩ := P.framed.enough x v
  rw [← ha]
  exact (global_apply P Q f a ⟨x,hx⟩).trans (P.onFibers_apply Q f a ⟨x,hx⟩)

def overEquiv (U : Opens X) :
    (P.sheaf.over U ⟶ Q.sheaf.over U) ≃ sec (bundle P Q).sheaf U :=
  (InternalHom.localHom P.sheaf Q.sheaf U).trans (RankDescent.localIso (iso P Q).symm U).toEquiv

theorem over_apply (f : P.sheaf.over U ⟶ Q.sheaf.over U)
    (h : T ≤ U) (a : sec P.sheaf T) (y : T) :
    value P Q (overEquiv P Q U f) ⟨y.val,h y.property⟩ (P.predicate.ev a y) =
      Q.predicate.ev (f.val.app (Opposite.op
        (InternalHom.under (X := InternalHom.space A.functions) h)) a) y := by
  have he : (iso P Q).hom.val.app (Opposite.op U) (overEquiv P Q U f) =
      InternalHom.localHom P.sheaf Q.sheaf U f :=
    (RankDescent.localIso (iso P Q) U).apply_symm_apply _
  refine (iso_apply P Q (overEquiv P Q U f) h a y).symm.trans ?_
  rw [he,InternalHom.localHom_apply]

def holomorphic (U : Opens X) :
    (P.sheaf.over U ⟶ Q.sheaf.over U) ≃
      {a : ∀ y : U, V y.val →ₗ[ℂ] W y.val // (bundle P Q).data.IsSection U a} :=
  (overEquiv P Q U).trans ((bundle P Q).data.sectionsEquiv U)

end HomBundle

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
