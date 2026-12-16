module

public import ANNS.ChapterII.GeometricDescentMaps

/-! # ANNS II.3.103. Equivalence on all morphisms and the rectangular matrix formula on each fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open CousinData.Vector (Model)
open Splitting

namespace Continuous
variable {M N : Modules.Mod (space (Functions.continuous S))}
    (b : Frames M r) (d : Frames N s)

def homEquiv : (M ⟶ N) ≃
    {q : ∀ x, Fiber b.transition x →L[ℂ] Fiber d.transition x //
      Continuous (bundleMap (Model r) (Model s) q)} :=
  (transfer b d (charts b.transition) (charts d.transition)).trans continuousHomEquiv

theorem homEquiv_apply (u : M ⟶ N) (a : sec M T) (x : T) :
    (regular d.transition).ev ((iso d).hom.val.app (op T) (u.val.app (op T) a)) x =
      (homEquiv b d u).val x.val ((regular b.transition).ev ((iso b).hom.val.app (op T) a) x) :=
  (congrArg (fun z ↦ (regular d.transition).ev z x)
    (transfer_apply b d (charts b.transition) (charts d.transition) u a)).symm.trans
      (continuousHomEquiv_apply _ _ _)

theorem homEquiv_matrix (u : M ⟶ N) (p : b.I × d.I) (x : b.common d p)
    (v : Fiber b.transition x.val) :
    read d.transition p.2 x.val ((homEquiv b d u).val x.val v) =
      fiberMatrix b d u p x *ᵥ read b.transition p.1 x.val v :=
  fiber_formula b d (charts b.transition) (charts d.transition) u _
    (fun a y ↦ continuousHomEquiv_apply _ a y) p x v

end Continuous

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]

namespace Smooth
variable {M N : Modules.Mod (space (smoothRing H S))}
    (b : Frames M r) (d : Frames N s)

def homEquiv : (M ⟶ N) ≃
    {q : ∀ x, Fiber b.transition x →L[ℂ] Fiber d.transition x //
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,Model r)) (𝓘(ℝ,H).prod 𝓘(ℝ,Model s)) ∞
         (bundleMap (Model r) (Model s) q)} :=
  (transfer b d (charts b.transition) (charts d.transition)).trans smoothHomEquiv

theorem homEquiv_apply (u : M ⟶ N) (a : sec M T) (x : T) :
    (regular d.transition).ev ((iso d).hom.val.app (op T) (u.val.app (op T) a)) x =
      (homEquiv b d u).val x.val ((regular b.transition).ev ((iso b).hom.val.app (op T) a) x) :=
  (congrArg (fun z ↦ (regular d.transition).ev z x)
    (transfer_apply b d (charts b.transition) (charts d.transition) u a)).symm.trans
      (smoothHomEquiv_apply _ _ _)

theorem homEquiv_matrix (u : M ⟶ N) (p : b.I × d.I) (x : b.common d p)
    (v : Fiber b.transition x.val) :
    read d.transition p.2 x.val ((homEquiv b d u).val x.val v) =
      fiberMatrix b d u p x *ᵥ read b.transition p.1 x.val v :=
  fiber_formula b d (charts b.transition) (charts d.transition) u _
    (fun a y ↦ smoothHomEquiv_apply _ a y) p x v

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
