module

public import ANNS.ChapterII.OpenRankLift
public import ANNS.ChapterII.OpenRankCombine

/-! # ANNS II.3.103. Finite local freeness and rank of an arbitrary family on a clopen decomposition. -/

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

variable {ι : Type u} {B : ι → Opens X}
    {H : ∀ i, (TopCat.of (B i)).Sheaf CommRingCat.{u}}
    (e : ∀ i, onRing (ring X) (B i) ≅ ring (subspace (H i)))
    (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j)))

include hc in
theorem finite_iff :
    FiniteLocallyFree M ↔ ∀ i, FiniteLocallyFree ((restrict (e i)).obj M) := by
  refine ⟨fun h i ↦ finite_restrict (e i) h,fun h ↦ locally_trivial_iff.mpr ?_⟩
  intro x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup B by rw [hc]; trivial)
  obtain ⟨P,hp,r,⟨b⟩⟩ := locally_trivial (h i) ⟨x,hi⟩
  exact ⟨out P,out_mem hp,r,⟨lift (e i) b⟩⟩

variable (F : ∀ i, Modules.Mod (subspace (H i)))

include hc hd in
theorem finite_combine (k : ∀ i, FiniteLocallyFree (F i)) : FiniteLocallyFree (combine e F) :=
  (finite_iff e hc).mpr fun i ↦ finite_of_iso (partIso e F hd i) (k i)

include hc hd in
theorem rank_combine [∀ x : X, Nontrivial (X.presheaf.stalk x)]
    (t : ι → ℕ) (k : ∀ i, Rank (F i) (t i)) (i : ι) {x : X} (hx : x ∈ B i) :
    Twist.rank (finite_combine e hc hd F (fun j ↦ (k j).finite)) x = t i := by
  have b := Frames.ofRank (rank_of_iso (partIso e F hd i) (k i))
  obtain ⟨j,hj⟩ := b.around ⟨x,hx⟩
  exact (lift (e i) (b.e j)).rank_eq _ (out_mem hj)

end ANNS.ChapterII.Ringed.OpenRank
