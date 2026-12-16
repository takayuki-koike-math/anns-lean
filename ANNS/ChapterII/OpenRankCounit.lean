module

public import ANNS.ChapterII.OpenRankExtension

/-! # ANNS II.3.103. Restricting a direct image returns the original module. -/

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

variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

variable (F : Modules.Mod (subspace G))

theorem compare_natural (k : Q ≤ P) (z : sec (localize a F) P) :
    resM k (compare a F P z) = compare a F Q (resM k z) := by
  change resM k (resM (M := F) (inside_out P).ge z) =
    resM (M := F) (inside_out Q).ge (resM (M := F) (innerLE W (liftLE k)) z)
  rw [res_comp,res_comp]

def counit : localize a F ⟶ F where
  val := {
    app P := by
      let l := ModuleCat.ofHom (compare a F P.unop)
      exact l
    naturality := by
      intro P Q k
      ext z
      exact (compare_natural a F k.unop.le z).symm }

theorem compare_bijective (P : Opens W) : Function.Bijective (compare a F P) := by
  have hr : Function.LeftInverse (resM (M := F) (inside_out P).le)
      (compare a F P) := by
    intro z
    change resM (M := F) (inside_out P).le (resM (M := F) (inside_out P).ge z) = z
    rw [res_comp,res_id]
  have hl : Function.RightInverse (resM (M := F) (inside_out P).le)
      (compare a F P) := by
    intro z
    change resM (M := F) (inside_out P).ge (resM (M := F) (inside_out P).le z) = z
    rw [res_comp,res_id]
  exact ⟨hr.injective,hl.surjective⟩

theorem iso_sections (u : M ⟶ N) (h : ∀ T : Opens X, Function.Bijective (u.val.app (op T))) :
    IsIso u :=
  isIso_of_local u (fun _ : PUnit.{u+1} ↦ ⊤) (by simp) (fun _ {_} _ ↦ h _)

def counitIso : localize a F ≅ F :=
  letI := iso_sections (counit a F) (compare_bijective a F)
  asIso (counit a F)

end ANNS.ChapterII.Ringed.OpenRank
