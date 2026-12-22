module

public import ANNS.ChapterIII.SerreCanonicalRestriction
public import ANNS.ChapterIII.SerreRankSplit

/-! # ANNS III.2.121. Simultaneous splitting of a locally free sheaf and its twisted dual -/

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

variable {M : Coefficients A} (h : Modules.FiniteLocallyFree M) (b : A.Pure n)

abbrev localGroup (q : ℕ) (i : ranks h) :=
  Group (A.openAtlas (locus h i)) (restrict h i) q

abbrev localTwisted (l : ℕ) (i : ranks h) :=
  Group (A.openAtlas (locus h i))
    (twist (Atlas.open_pure b (locus h i)) (restrict h i)) l

variable [T2Space X] [CompactSpace X]

def splitTwisted (l : ℕ) : Group A (twist b M) l ≃ₗ[ℂ] (∀ i, localTwisted h b l i) :=
  (splitGroup h (twist b M) l).trans
    (LinearEquiv.piCongrRight fun i ↦ Group.change (A := A.openAtlas (locus h i)) l
      (OnOpen.dualTwist b (locus h i) h))

theorem finiteTwistedOn (l : ℕ) (i : ranks h) :
    FiniteDimensional ℂ (localTwisted h b l i) :=
  let _ := compact_locus h i
  (finite_pair (Atlas.open_pure b (locus h i))
    (E := Gluing.ofModule (restricted_rank h i))
    (Gluing.sectionIso (restricted_rank h i)) 0 l).2

include h in
theorem finiteTwisted (l : ℕ) : FiniteDimensional ℂ (Group A (twist b M) l) := by
  let _ := (ranks_finite h).fintype
  have : ∀ i, FiniteDimensional ℂ (localTwisted h b l i) := finiteTwistedOn h b l
  exact Module.Finite.equiv (splitTwisted h b l).symm

def localDuality (q : ℕ) (hq : q ≤ n) (i : ranks h) :
    localGroup h q i ≃ₗ[ℂ] Module.Dual ℂ (localTwisted h b (n-q) i) :=
  let _ := finiteTwistedOn h b (n-q) i
  (onLocus h b i q hq).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm

end Serre

end ANNS.ChapterIII.ComplexGeometry
