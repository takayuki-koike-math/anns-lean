module

public import ANNS.ChapterIII.BundleOpenSections
public import ANNS.ChapterIII.BundleSheafMaps
public import ANNS.ChapterII.PointFiberBundleMap

/-! # ANNS III.2.12, (143). The fiber is the residue quotient, by evaluation of sections -/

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

set_option maxRecDepth 4096
open PointFiber ANNS.ChapterII.Ringed.Descent.Twist.LocalCoordinates Modules
attribute [local instance] PointFiber.fiberModule

def formula_143 (x : X) : PointFiber.fiber A.object x P.sheaf ≃ₗ[ℂ] V x :=
  PointFiber.evaluation P.framed x

theorem formula_143_germ {T : Opens X} (y : T) (a : sec P.sheaf T) :
    P.formula_143 y.val (Submodule.Quotient.mk (germ P.sheaf y.property a)) =
      (P.sectionsEquiv T a).val y :=
  PointFiber.evaluation_section P.framed y a

/-- Membership in mₓ times the full stalk. -/
abbrev residueZero (S : LocRingSpC) (x : S.space) (M : Modules.Mod S.space.toRingedSpace)
    (u : stalk M x) : Prop :=
  u ∈ IsLocalRing.maximalIdeal (S.space.presheaf.stalk x) •
    (⊤ : Submodule (S.space.presheaf.stalk x) (stalk M x))

theorem vanish_iff {T : Opens X} (y : T) (a : sec P.sheaf T) :
    (P.sectionsEquiv T a).val y = 0 ↔
      residueZero A.object y.val P.sheaf (germ P.sheaf y.property a) := by
  rw [← P.formula_143_germ y a,map_eq_zero_iff _ (P.formula_143 y.val).injective]
  exact Submodule.Quotient.mk_eq_zero _

theorem formula_143_map (a : P.sheaf ⟶ Q.sheaf) (x : X)
    (z : PointFiber.fiber A.object x P.sheaf) :
    Q.formula_143 x (PointFiber.fiberMap (S := A.object) x a z) =
      P.onFibers Q a x (P.formula_143 x z) :=
  PointFiber.evaluation_map P.framed Q.framed a x z

theorem formula_143_linear (h : P.IsMap Q b) (x : X)
    (z : PointFiber.fiber A.object x P.sheaf) :
    Q.formula_143 x (PointFiber.fiberMap (S := A.object) x (P.map Q b h) z) =
      b x (P.formula_143 x z) := by
  rw [P.formula_143_map Q,P.fibers_map Q h]

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
