module

public import ANNS.ChapterIII.RankPieces

/-! # ANNS III.2.12 after (143). Restriction and reconstruction on each rank locus -/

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

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

namespace Varying

open Locus FunctionRegularity.OpenRestriction

variable {M N : Modules.Mod (space A.functions)} (h : Modules.FiniteLocallyFree M)
    (k : Modules.FiniteLocallyFree N)

def bundle (r : ℕ) : Object (A.openAtlas (part h r)) r :=
  Gluing.ofModule ((const_iff h (part h r) r).mpr le_rfl)

def iso (r : ℕ) : (onOpen A (part h r)).obj M ≅ (bundle h r).sheaf :=
  Gluing.sectionIso ((const_iff h (part h r) r).mpr le_rfl)

theorem component {x y : X} (hy : y ∈ connectedComponent x) :
    y ∈ part h (number h x) :=
  (IsLocallyConstant.iff_isOpen_fiber.mpr (fun r ↦ (part h r).isOpen) :
    IsLocallyConstant (number h)).apply_eq_of_isPreconnected
      isConnected_connectedComponent.isPreconnected hy mem_connectedComponent

def localIso {U : Opens X} (hs : IsPreconnected (U : Set X)) (hx : x ∈ U) :
    Σ P : Object (A.openAtlas U) (number h x), (onOpen A U).obj M ≅ P.sheaf := by
  have hr : Modules.Rank ((onOpen A U).obj M) (number h x) :=
    (const_iff h U (number h x)).mpr fun _ hy ↦ component h (x := x) (hs.subset_connectedComponent hx hy)
  exact ⟨Gluing.ofModule hr,Gluing.sectionIso hr⟩

end Varying

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
