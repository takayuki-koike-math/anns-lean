module

public import ANNS.ChapterIII.BundleInverse
public import ANNS.ChapterIII.BundleSheafMaps

/-! # ANNS III.2.12. Isomorphisms of bundles and their sheaves of sections -/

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

def Iso := {d : ∀ x, V x ≃ₗ[ℂ] W x // P.IsMap Q (fun x ↦ (d x).toLinearMap)}

def totalIso (d : P.Iso Q) : P.total.Biholo Q.total where
  e := {
    toFun z := ⟨z.proj,d.val z.proj z.snd⟩
    invFun z := ⟨z.proj,(d.val z.proj).symm z.snd⟩
    left_inv := by rintro ⟨x,v⟩; simp
    right_inv := by rintro ⟨x,v⟩; simp }
  hol := d.property
  inv := P.inverse Q d.val d.property

def fiberIso (a : P.sheaf ≅ Q.sheaf) (x : X) : V x ≃ₗ[ℂ] W x where
  toLinearMap := P.onFibers Q a.hom x
  invFun := Q.onFibers P a.inv x
  left_inv v := by
    change Q.onFibers P a.inv x (P.onFibers Q a.hom x v) = _
    rw [← P.onFibers_comp Q P,a.hom_inv_id,P.onFibers_id]
  right_inv w := by
    change P.onFibers Q a.hom x (Q.onFibers P a.inv x w) = _
    rw [← Q.onFibers_comp P Q,a.inv_hom_id,Q.onFibers_id]

def sheafIso (d : P.Iso Q) : P.sheaf ≅ Q.sheaf where
  hom := P.map Q _ d.property
  inv := Q.map P _ (P.inverse Q _ d.property)
  hom_inv_id := by
    ext T u
    apply P.predicate.ext
    intro x
    exact (Q.map_apply P (P.inverse Q d.val d.property) _ x).trans
      ((congrArg (d.val x.val).symm (P.map_apply Q d.property u x)).trans
        ((d.val x.val).symm_apply_apply _))
  inv_hom_id := by
    ext T u
    apply Q.predicate.ext
    intro x
    exact (P.map_apply Q d.property _ x).trans
      ((congrArg (d.val x.val) (Q.map_apply P (P.inverse Q d.val d.property) u x)).trans
        ((d.val x.val).apply_symm_apply _))

def isoEquiv : (P.sheaf ≅ Q.sheaf) ≃ P.Iso Q where
  toFun a := ⟨P.fiberIso Q a,P.onFibers_hol Q a.hom⟩
  invFun := P.sheafIso Q
  left_inv a := CategoryTheory.Iso.ext (P.map_fibers Q a.hom)
  right_inv d := by
    apply Subtype.ext
    funext x
    apply LinearEquiv.ext
    intro v
    exact DFunLike.congr_fun (congrFun (P.fibers_map Q d.property) x) v

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
