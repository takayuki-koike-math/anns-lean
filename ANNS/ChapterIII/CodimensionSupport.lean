module

public import ANNS.ChapterIII.Hypersurfaces
public import ANNS.ChapterIII.HypersurfaceDimension

/-! # ANNS III.2.51. The codimension of a closed complex subspace is read on its support -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Codimension

open Dimension
open scoped ENat

theorem support_dimension (h : IsComplexSpace R) (J : DefiningIdeal R)
    (hj : LocallyFinitelyGenerated J.asModule) (p : J.base) :
    ofGerm R p.val (setGerm R p.val J.support) = localDim J.object p := by
  rw [ofGerm,germIdeal_eq,nullstellensatz h J hj,radical_stalk,quotient_radical_dim]
  exact ringKrullDim_eq_of_ringEquiv (J.stalkQuotient p)

theorem closed_formula (h : IsComplexSpace R) (J : DefiningIdeal R)
    (hj : LocallyFinitelyGenerated J.asModule) (p : J.base) :
    (atPoint R J.support p.val : Value) + localDim J.object p = localDim R p.val := by
  rw [← support_dimension h J hj]
  exact (formula_162 h (analytic_support J hj) p.property).2

theorem atPoint_closed (h : IsComplexSpace R) (J : DefiningIdeal R)
    (hj : LocallyFinitelyGenerated J.asModule) (p : J.base)
    (hr : localDim R p.val = n) (hp : localDim J.object p = m) :
    atPoint R J.support p.val = n - m :=
  atPoint_eq hr ((support_dimension h J hj p).trans hp)

theorem closed_add (h : IsComplexSpace R) (J : DefiningIdeal R)
    (hj : LocallyFinitelyGenerated J.asModule) (p : J.base)
    (hr : localDim R p.val = n) (hp : localDim J.object p = m) :
    atPoint R J.support p.val + m = n := by
  have e := closed_formula h J hj p
  rw [hr,hp] at e
  exact_mod_cast e

end Codimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
