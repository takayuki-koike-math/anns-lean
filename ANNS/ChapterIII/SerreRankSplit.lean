module

public import ANNS.ChapterIII.SerreClopen
public import ANNS.ChapterIII.SerreFiniteProduct

/-! # ANNS III.2.121. Decomposing cohomology by the ranks of an auxiliary locally free sheaf -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

open InternalHom (space)
variable {M : Coefficients A} (h : Modules.FiniteLocallyFree M)
    (N : Coefficients A)

abbrev slice (i : ranks h) := (Varying.onOpen A (locus h i)).obj N
abbrev spread (i : ranks h) := (extend A (locus h i)).obj (slice h N i)

/-- The partition is determined by M. It also splits N, independently
of the rank of N. In particular N can be the twisted dual. -/
def splitSheaf : N ≅ ∏ᶜ (spread h N) :=
  (OpenRank.isoEquiv (X := space A.functions) (B := locus h)
    (H := fun i ↦ (A.openAtlas (locus h i)).functions.sheaf)
    (fun i ↦ matching A (locus h i)) (cover h) (disjoint h)).symm
    fun i ↦ (OpenRank.partIso (X := space A.functions) (B := locus h)
      (H := fun j ↦ (A.openAtlas (locus h j)).functions.sheaf)
      (fun j ↦ matching A (locus h j)) (slice h N) (disjoint h) i).symm

variable [T2Space X] [CompactSpace X]

def splitGroup (q : ℕ) : Group A N q ≃ₗ[ℂ]
    (∀ i : ranks h, Group (A.openAtlas (locus h i)) (slice h N i) q) :=
  let _ := (ranks_finite h).fintype
  ((Group.change q (splitSheaf h N)).trans (Group.productIso (spread h N) q)).trans
    (LinearEquiv.piCongrRight fun i ↦ onClopen (A := A) (locus h i) (slice h N i)
      (GeometricDescent.Locus.clopen (B := A.functions) h i.val).isClosed q)

end Serre

end ANNS.ChapterIII.ComplexGeometry
