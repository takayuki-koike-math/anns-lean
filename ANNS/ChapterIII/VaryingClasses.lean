module

public import ANNS.ChapterIII.VaryingBundle
public import ANNS.ChapterII.OpenRankClassification

/-! # ANNS III.2.12. The class of a varying-rank module, with no uniform rank bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 330000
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

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

namespace Varying

open Locus FunctionRegularity.OpenRestriction

variable {M N : Modules.Mod (space A.functions)} (h : Modules.FiniteLocallyFree M)
    (k : Modules.FiniteLocallyFree N)

local instance nonzero (A : Atlas X) (x : X) :
    Nontrivial ((space A.functions).presheaf.stalk x) :=
  let := A.functions.stalk_local x
  inferInstanceAs (Nontrivial (A.functions.presheaf.stalk x))

def separate (A : Atlas X) :
    OpenRank.FiniteClasses (space A.functions) ≃
      Σ ρ : LocallyConstant X ℕ, ∀ r,
        RankDescent.Classes (space (A.openAtlas (OpenRank.region ρ r)).functions) r :=
  OpenRank.varyingEquiv (X := space A.functions)
    (Y := fun U ↦ (A.openAtlas U).functions.sheaf)
    (fun U ↦ Locus.coefficients (B := A.functions) (C := (A.openAtlas U).functions)
      (compatible A U))

def classify (A : Atlas X) :
    OpenRank.FiniteClasses (space A.functions) ≃
      Σ ρ : LocallyConstant X ℕ, ∀ r, BundleClasses (A.openAtlas (OpenRank.region ρ r)) r :=
  (separate A).trans (Equiv.sigmaCongrRight
    fun ρ ↦ Equiv.piCongrRight fun r ↦ (classification (A.openAtlas (OpenRank.region ρ r)) r).symm)

theorem classify_rank (x : X) :
    (classify A (OpenRank.ofFinite h)).1 x = number h x := rfl

theorem classify_piece (r : ℕ) :
    (classify A (OpenRank.ofFinite h)).2 r = bundleClass (bundle h r) := by
  change (classification (A.openAtlas (part h r)) r).symm
    ((separate A (OpenRank.ofFinite h)).2 r) = _
  have he : (separate A (OpenRank.ofFinite h)).2 r =
      RankDescent.ofModule ((const_iff h (part h r) r).mpr le_rfl) :=
    OpenRank.separateAt_eq (ρ := OpenRank.profile (OpenRank.ofFinite h))
      (Y := fun i ↦ (A.openAtlas (part h i)).functions.sheaf)
      (fun i ↦ Locus.coefficients (B := A.functions) (C := (A.openAtlas (part h i)).functions)
        (compatible A _)) ⟨OpenRank.ofFinite h,rfl⟩ h rfl r _
  rw [he]
  exact classification_symm _

end Varying

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
