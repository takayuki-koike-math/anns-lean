module

public import ANNS.ChapterIII.GlobalPotentialPatch
public import ANNS.ChapterIII.PshReducedSame
public import ANNS.ChapterIII.TripleObstruction
public import ANNS.ChapterIII.FunctionPrincipalIdeal

/-! # ANNS III.2.92. The reduced analytic subspace of the plane with equation xy(x−y)=0. -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

open Plurisubharmonic.TriplePoint

namespace Triple

open ReducedFunctions Resolution.GradientBridge

def plane : Opens (H 2) := ⊤

theorem hol : AnalyticOnNhd ℂ poly (plane : Set (H 2)) := fun z _ ↦ poly_analytic z

def carrier : Set (model plane).space := (principal hol).support

theorem mem (q : plane) : q ∈ carrier ↔ poly q.val = 0 := principal_support hol q

theorem analytic : AnalyticSubset (model plane) carrier :=
  analytic_support _ (principal_coherent hol).1

def J : DefiningIdeal (model plane) := vanishing (model plane) carrier

theorem ambient : IsComplexSpace (model plane) :=
  example_2_31_i (example_2_3_domain plane)

theorem support (q : plane) : q ∈ J.support ↔ poly q.val = 0 := by
  rw [J,support_vanishing analytic,mem]

theorem space : IsComplexSpace J.object := (canonical ambient analytic).2.1

theorem isReduced : Reduced J.object := (canonical ambient analytic).2.2.1

theorem presentation :
    Presentation (functions space isReduced) (coordinates J) :=
  ReducedFunctions.presentation J space isReduced (theorem_2_163 ambient analytic)

def origin : J.base := ⟨⟨0,trivial⟩,(support _).mpr poly_zero⟩

def valueFn (x : J.object.space) := traceFn (coordinates J x)

theorem equation (p : J.object.space) : poly (coordinates J p) = 0 :=
  (support p.val).mp p.property

theorem origin_value : coordinates J origin = 0 := rfl

theorem range_j : range (coordinates J) = {z | poly z = 0} := by
  ext z
  exact ⟨by rintro ⟨p,rfl⟩; exact equation p,
    fun h ↦ ⟨⟨⟨z,trivial⟩,(support _).mpr h⟩,rfl⟩⟩

end Triple

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
