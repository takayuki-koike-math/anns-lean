module

public import ANNS.ChapterIII.BundleSheafMaps

/-! # ANNS III.2.12–13. Morphisms of section sheaves are additive on fibers. -/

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

theorem onFibers_zero (x : X) (v : V x) : P.onFibers Q 0 x v = 0 := by
  obtain ⟨T,hx,u,hu⟩ := P.framed.enough x v
  rw [← hu]
  exact (P.onFibers_apply Q 0 u ⟨x,hx⟩).symm

theorem onFibers_add (a c : P.sheaf ⟶ Q.sheaf) (x : X) (v : V x) :
    P.onFibers Q (a+c) x v = P.onFibers Q a x v + P.onFibers Q c x v := by
  obtain ⟨T,hx,u,hu⟩ := P.framed.enough x v
  rw [← hu]
  exact (P.onFibers_apply Q (a+c) u ⟨x,hx⟩).symm.trans
    (congrArg₂ (· + ·) (P.onFibers_apply Q a u ⟨x,hx⟩) (P.onFibers_apply Q c u ⟨x,hx⟩))

theorem sheafMap_ext {a c : P.sheaf ⟶ Q.sheaf}
    (h : ∀ x, ∀ v : V x, P.onFibers Q a x v = P.onFibers Q c x v) : a = c :=
  (P.homEquiv Q).injective (Subtype.ext (funext fun x ↦ LinearMap.ext (h x)))

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
