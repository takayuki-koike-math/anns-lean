module

public import ANNS.ChapterIII.SumBundleMaps
public import ANNS.ChapterIII.BundleAdditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # ANNS p.404. The section sheaf of the sum is the categorical biproduct. -/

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

namespace DirectSum

def diagram : BinaryBicone P.sheaf Q.sheaf where
  pt := (bundle P Q).sheaf
  fst := (bundle P Q).data.map P _ (fst P Q)
  snd := (bundle P Q).data.map Q _ (snd P Q)
  inl := P.map (bundle P Q).data _ (inl P Q)
  inr := Q.map (bundle P Q).data _ (inr P Q)
  inl_fst := by
    apply P.sheafMap_ext P
    intro x v
    rw [P.onFibers_comp (bundle P Q).data P,P.fibers_map,
      (bundle P Q).data.fibers_map,P.onFibers_id]
    rfl
  inl_snd := by
    apply P.sheafMap_ext Q
    intro x v
    rw [P.onFibers_comp (bundle P Q).data Q,P.fibers_map,
      (bundle P Q).data.fibers_map,P.onFibers_zero]
    rfl
  inr_fst := by
    apply Q.sheafMap_ext P
    intro x v
    rw [Q.onFibers_comp (bundle P Q).data P,Q.fibers_map,
      (bundle P Q).data.fibers_map,Q.onFibers_zero]
    rfl
  inr_snd := by
    apply Q.sheafMap_ext Q
    intro x v
    rw [Q.onFibers_comp (bundle P Q).data Q,Q.fibers_map,
      (bundle P Q).data.fibers_map,Q.onFibers_id]
    rfl

def bilimit : (diagram P Q).IsBilimit := by
  apply isBinaryBilimitOfTotal
  let S := (bundle P Q).data
  apply S.sheafMap_ext S
  intro x v
  dsimp only [diagram]
  rw [S.onFibers_add,S.onFibers_comp P S,S.onFibers_comp Q S,
    P.fibers_map,Q.fibers_map,S.fibers_map,S.fibers_map,S.onFibers_id]
  exact Prod.ext (add_zero _) (zero_add _)

end DirectSum

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
