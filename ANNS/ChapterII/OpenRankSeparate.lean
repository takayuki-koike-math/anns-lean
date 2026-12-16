module

public import ANNS.ChapterII.OpenRankProfile
public import ANNS.ChapterII.RankDescentClassification

/-! # ANNS II.3.103. The rank function and the classes on its fibers detect isomorphism. -/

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

def sample (z : At ρ) : FiniteModule X := Quotient.out (s := finiteRelation X) z.val

theorem sample_eq (z : At ρ) : ofFinite (sample z).property = z.val :=
  Quotient.out_eq (s := finiteRelation X) z.val

theorem sample_rank (z : At ρ) (x : X) : Twist.rank (sample z).property x = ρ x := by
  rw [← profile_apply,sample_eq,z.property]

theorem sample_restrict (z : At ρ) (r : ℕ) :
    Rank ((restrict (e r)).obj (sample z).val) r :=
  rank_of_constant (e r) (sample z).property (fun x ↦ (sample_rank z x.val).trans x.property)

def separateAt (z : At ρ) (r : ℕ) : Classes (subspace (Y r)) r :=
  ofModule (sample_restrict e z r)

theorem separateAt_eq (z : At ρ) (h : FiniteLocallyFree M) (hz : z.val = ofFinite h)
    (r : ℕ) (hr : Rank ((restrict (e r)).obj M) r) :
    separateAt e z r = ofModule hr :=
  (module_eq _ _).mpr (((finite_eq _ _).mp ((sample_eq z).trans hz)).map
    ((restrict (e r)).mapIso))

theorem separateAt_injective : Function.Injective (separateAt e) := by
  intro z w h
  obtain ⟨u⟩ : Nonempty ((sample z).val ≅ (sample w).val) := by
    have k (i : ULift.{u} ℕ) := (module_eq (sample_restrict e z i.down)
      (sample_restrict e w i.down)).mp (congrFun h i.down)
    exact ⟨(isoEquiv (B := regions ρ) (H := fun i ↦ Y i.down) (fun i ↦ e i.down)
      (regions_cover ρ) (regions_disjoint ρ)).symm (fun i ↦ (k i).some)⟩
  apply Subtype.ext
  rw [← sample_eq z,← sample_eq w]
  exact (finite_eq _ _).mpr ⟨u⟩

end ANNS.ChapterII.Ringed.OpenRank
