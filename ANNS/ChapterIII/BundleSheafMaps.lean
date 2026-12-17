module

public import ANNS.ChapterIII.BundleOperator

/-! # ANNS III.2.12–13. Fully faithful holomorphic sections without a rank condition -/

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

def map (b : ∀ x, V x →ₗ[ℂ] W x) (h : P.IsMap Q b) : P.sheaf ⟶ Q.sheaf :=
  BundleSections.Compatible.map (P.compatible Q h)

theorem map_apply (h : P.IsMap Q b) {T : Opens X} (s : sec P.sheaf T) (x : T) :
    Q.predicate.ev ((P.map Q b h).val.app (Opposite.op T) s) x =
      b x.val (P.predicate.ev s x) :=
  BundleSections.Compatible.map_apply (P.compatible Q h) s x

def onFibers (a : P.sheaf ⟶ Q.sheaf) (x : X) : V x →ₗ[ℂ] W x :=
  P.framed.family a x

theorem onFibers_apply (a : P.sheaf ⟶ Q.sheaf) {T : Opens X}
    (s : sec P.sheaf T) (x : T) :
    Q.predicate.ev (a.val.app (Opposite.op T) s) x =
      P.onFibers Q a x.val (P.predicate.ev s x) :=
  P.framed.family_apply a s x

theorem onFibers_hol (a : P.sheaf ⟶ Q.sheaf) :
    P.IsMap Q (P.onFibers Q a) :=
  (P.map_iff Q).mpr (P.framed.compatible a)

def homEquiv : (P.sheaf ⟶ Q.sheaf) ≃ {b : ∀ x, V x →ₗ[ℂ] W x // P.IsMap Q b} where
  toFun a := ⟨P.onFibers Q a,P.onFibers_hol Q a⟩
  invFun b := P.map Q b.val b.property
  left_inv a := P.framed.map_family a
  right_inv b := Subtype.ext (P.framed.family_map (P.compatible Q b.property))

theorem fibers_map (h : P.IsMap Q b) :
    P.onFibers Q (P.map Q b h) = b := P.framed.family_map (P.compatible Q h)

theorem map_fibers (a : P.sheaf ⟶ Q.sheaf) :
    P.map Q (P.onFibers Q a) (P.onFibers_hol Q a) = a := P.framed.map_family a

theorem onFibers_id (x : X) (v : V x) :
    P.onFibers P (𝟙 P.sheaf) x v = v := by
  obtain ⟨T,hx,u,hu⟩ := P.framed.enough x v
  rw [← hu]
  exact (P.onFibers_apply P _ u ⟨x,hx⟩).symm

variable {Z' : X → Type} [∀ x, AddCommGroup (Z' x)] [∀ x, Module ℂ (Z' x)]
    [TopologicalSpace (TotalSpace (H t) Z')] (R : Presentation A Z' t)

theorem onFibers_comp (a : P.sheaf ⟶ Q.sheaf) (c : Q.sheaf ⟶ R.sheaf)
    (x : X) (v : V x) :
    P.onFibers R (a ≫ c) x v = Q.onFibers R c x (P.onFibers Q a x v) := by
  obtain ⟨T,hx,u,hu⟩ := P.framed.enough x v
  rw [← hu]
  exact (P.onFibers_apply R (a ≫ c) u ⟨x,hx⟩).symm.trans
    ((Q.onFibers_apply R c (a.val.app _ u) ⟨x,hx⟩).trans
      (congrArg (Q.onFibers R c x) (P.onFibers_apply Q a u ⟨x,hx⟩)))

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
