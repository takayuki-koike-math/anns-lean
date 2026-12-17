module

public import ANNS.ChapterIII.BundleSheafIso

/-! # ANNS III.2.11–13. The extra rank condition from Chapter I, §7.7 -/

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

def Restricted (b : ∀ x, V x →ₗ[ℂ] W x) : Prop :=
  P.IsMap Q b ∧ IsLocallyConstant (fun x ↦ Module.finrank ℂ (LinearMap.range (b x)))

theorem restricted_of_injective (hb : P.IsMap Q b) (hin : ∀ x, Injective (b x)) :
    P.Restricted Q b := by
  refine ⟨hb, IsLocallyConstant.of_constant _ ?_⟩
  intro x y
  rw [LinearMap.finrank_range_of_inj (hin x),LinearMap.finrank_range_of_inj (hin y),
    P.rank x,P.rank y]

theorem restricted_of_surjective (hb : P.IsMap Q b) (hs : ∀ x, Surjective (b x)) :
    P.Restricted Q b := by
  refine ⟨hb, IsLocallyConstant.of_constant _ ?_⟩
  intro x y
  rw [LinearMap.range_eq_top.mpr (hs x),LinearMap.range_eq_top.mpr (hs y),
    finrank_top,finrank_top,Q.rank x,Q.rank y]

theorem iso_restricted (d : P.Iso Q) :
    P.Restricted Q (fun x ↦ (d.val x).toLinearMap) :=
  P.restricted_of_injective Q d.property fun x ↦ (d.val x).injective

theorem identity_map : P.IsMap P (fun _ ↦ LinearMap.id) := identity P.total

theorem iso_inverse (d : P.Iso Q) :
    Q.Restricted P (fun x ↦ (d.val x).symm.toLinearMap) :=
  Q.restricted_of_injective P (P.inverse Q d.val d.property)
    fun x ↦ (d.val x).symm.injective

variable {L : X → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace (H t) L)] (R : Presentation A L t)

theorem comp {d : ∀ x, W x →ₗ[ℂ] L x} (hb : P.IsMap Q b) (hd : Q.IsMap R d) :
    P.IsMap R (fun x ↦ (d x).comp (b x)) :=
  fun z ↦ (hd _).comp (F := fun z : TotalSpace (H r) V ↦ (⟨z.proj,b z.proj z.snd⟩ : TotalSpace (H s) W)) (hb z)

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
