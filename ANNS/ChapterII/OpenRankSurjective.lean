module

public import ANNS.ChapterII.OpenRankSeparate

/-! # ANNS II.3.103. Every family of fixed-rank classes occurs on the specified regions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.OpenRank

open SheafModules.CompactMV.Intrinsic (ambient inc onRing)
open Modules hiding ambient inc
open Descent Descent.Frame RankDescent
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X} {r s : ℕ}

variable [∀ x : X, Nontrivial (X.presheaf.stalk x)]
    {ρ : LocallyConstant X ℕ} {Y : ∀ r, (TopCat.of (region ρ r)).Sheaf CommRingCat.{u}}
    (e : ∀ r, onRing (ring X) (region ρ r) ≅ ring (subspace (Y r)))

theorem separateAt_surjective : Function.Surjective (separateAt e) := by
  intro v
  let F (r : ℕ) : OfRank (subspace (Y r)) r :=
    Quotient.out (s := isoRelation _ r) (v r)
  let A (i : ULift.{u} ℕ) := (F i.down).val
  let J (i : ULift.{u} ℕ) := Y i.down
  let c (i : ULift.{u} ℕ) : onRing (ring X) (regions ρ i) ≅ ring (subspace (J i)) := e i.down
  have k (i : ULift.{u} ℕ) : Rank (A i) i.down := (F i.down).property
  have h := finite_combine (H := J) c (regions_cover ρ) (regions_disjoint ρ) A
    (fun i ↦ (k i).finite)
  have p : profile (ofFinite h) = ρ := by
    apply LocallyConstant.ext
    intro x
    exact rank_combine (H := J) c (regions_cover ρ) (regions_disjoint ρ) A ULift.down k
      ⟨ρ x⟩ (x := x) rfl
  let z : At ρ := ⟨ofFinite h,p⟩
  refine ⟨z,?_⟩
  funext r
  let j := partIso (H := J) c A (regions_disjoint ρ) (ULift.up r)
  have hr : Rank ((restrict (e r)).obj (combine (H := J) c A)) r := rank_of_iso j (F r).property
  exact (separateAt_eq e z h rfl r hr).trans (((module_eq hr (F r).property).mpr ⟨j⟩).trans
    (Quotient.out_eq (s := isoRelation _ r) (v r)))

def atEquiv : At ρ ≃ ∀ r, Classes (subspace (Y r)) r :=
  Equiv.ofBijective _ ⟨separateAt_injective e,separateAt_surjective e⟩

end ANNS.ChapterII.Ringed.OpenRank
