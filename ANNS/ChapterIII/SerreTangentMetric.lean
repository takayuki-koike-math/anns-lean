module

public import ANNS.ChapterIII.CanonicalTransition
public import ANNS.ChapterIII.BundleBaseChange
public import ANNS.ChapterIII.SmoothMetricExists
public import ANNS.ChapterIII.BundleMetricChange
public import ANNS.ChapterIII.GlobalFundamental

/-! # ANNS III.2.121. The matrix of a smooth metric on the actual holomorphic tangent bundle -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

open HolBundle.Presentation

open Bidegree.WithFrame.Connection OneOne Atlas.Pure NormalCoordinates
open scoped ComplexOrder Matrix ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

namespace Hermitian
variable {h} (H₀ : (bundle h).data.Metric)

abbrev windowDisplay (h : A.Pure n) (p : X) : (bundle h).data.Display :=
  (bundle h).data.display ⟨n,h.coord p⟩ (h.admitted p) (partialFrame h p)

def entry (p x : X) : Mat n :=
  Matrix.of fun i j ↦ H₀.form x ((bundle h).data.write p x (Pi.single i 1))
    ((bundle h).data.write p x (Pi.single j 1))

theorem domain (p : X) {z : H n} (hz : z ∈ (h.coord p).target) :
    z ∈ (windowDisplay h p).domain :=
  ⟨hz,(h.coord p).map_target hz,(h.coord p).map_target hz⟩

theorem basis (p : X) {x : X} (hx : x ∈ (h.coord p).source) (i : Fin n) :
    (windowDisplay h p).basisVector x i = (bundle h).data.write p x (Pi.single i 1) :=
  (bundle h).data.write_localFrame (i := p) hx _

theorem entry_frame (p : X) {z : H n} (hz : z ∈ (h.coord p).target) :
    (entry H₀ p ((h.coord p).symm z))ᵀ =
      evalM ⟨z,domain p hz⟩ n (H₀.M (windowDisplay h p)) := by
  apply Matrix.ext
  intro i j
  refine Eq.trans ?_ (H₀.M_value (windowDisplay h p) ⟨z,domain p hz⟩ i j).symm
  change _ = H₀.form _ ((windowDisplay h p).basisVector ((h.coord p).symm z) j)
    ((windowDisplay h p).basisVector ((h.coord p).symm z) i)
  rw [basis p ((h.coord p).map_target hz),basis p ((h.coord p).map_target hz)]
  rfl

def central (x : X) := entry H₀ x x

theorem positive (x : X) : (central H₀ x).PosDef := by
  have hz := (h.coord x).map_source (h.mem x)
  have he := entry_frame H₀ x hz
  rw [(h.coord x).left_inv (h.mem x)] at he
  rw [central,← PosDef.transpose_iff,he]
  exact H₀.eval_posDef _ _

end Hermitian

end Tangent

end ANNS.ChapterIII.ComplexGeometry
