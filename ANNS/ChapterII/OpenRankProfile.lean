module

public import ANNS.ChapterII.OpenRankRecover
public import ANNS.ChapterII.RankDescentPointwise

/-! # ANNS II.3.103. Classify finite locally free modules first by their rank function. -/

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

abbrev FiniteModule (X : RingedSpace.{u}) :=
  {M : Modules.Mod X // FiniteLocallyFree M}

def finiteRelation (X : RingedSpace.{u}) : Setoid (FiniteModule X) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := {
    refl M := ⟨Iso.refl M.val⟩
    symm := fun ⟨a⟩ ↦ ⟨a.symm⟩
    trans := fun ⟨a⟩ ⟨b⟩ ↦ ⟨a ≪≫ b⟩ }

def FiniteClasses (X : RingedSpace.{u}) := Quotient (finiteRelation X)

def ofFinite (h : FiniteLocallyFree M) : FiniteClasses X :=
  Quotient.mk (finiteRelation X) ⟨M,h⟩

theorem finite_eq (h : FiniteLocallyFree M) (k : FiniteLocallyFree N) :
    ofFinite h = ofFinite k ↔ Nonempty (M ≅ N) := Quotient.eq

section
variable [∀ x : X, Nontrivial (X.presheaf.stalk x)]

def profile : FiniteClasses X → LocallyConstant X ℕ :=
  Quotient.lift (s := finiteRelation X)
    (fun F ↦ ⟨Twist.rank F.property,Twist.rank_locally_constant F.property⟩)
    (fun F G e ↦ LocallyConstant.ext fun x ↦ rank_iso F.property G.property x (Classical.choice e))

theorem profile_apply (h : FiniteLocallyFree M) (x : X) :
    profile (ofFinite h) x = Twist.rank h x := rfl

abbrev At (ρ : LocallyConstant X ℕ) := {z : FiniteClasses X // profile z = ρ}

def separateRanks :
    FiniteClasses X ≃ Σ ρ : LocallyConstant X ℕ, At ρ :=
  (Equiv.sigmaFiberEquiv profile).symm

end

def region {S : Type u} [TopologicalSpace S] (ρ : LocallyConstant S ℕ) (r : ℕ) : Opens S :=
  ⟨{x | ρ x = r},(IsLocallyConstant.iff_isOpen_fiber.mp ρ.isLocallyConstant) r⟩

variable (ρ : LocallyConstant X ℕ)

abbrev regions (i : ULift.{u} ℕ) := region ρ i.down

theorem regions_cover : iSup (regions ρ) = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨ULift.up (ρ x),rfl⟩

theorem regions_disjoint :
    Pairwise (fun i j ↦ Disjoint (regions ρ i) (regions ρ j)) := by
  intro i j hij
  rw [disjoint_iff]
  exact bot_unique fun x hx ↦ False.elim (hij (ULift.ext <|
    (show ρ x = i.down from hx.1).symm.trans hx.2))

end ANNS.ChapterII.Ringed.OpenRank
