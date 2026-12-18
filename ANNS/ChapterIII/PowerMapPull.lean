module

public import ANNS.ChapterIII.GlobalEquationPull

/-! # ANNS III.2.70. The power map pulls the point divisor back with its full multiplicity. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

namespace Power

open LocalEquation Fractions Principal Twist Twist.Multiplicity

theorem regular (m : ℕ) : Atlas.line.Regular Atlas.line (fun w ↦ w ^ m) :=
  fun _ ↦ Atlas.line_iff.mpr (Atlas.line_good.mpr (analyticAt_id.pow m))

def powerMap (m : ℕ) : base ⟶ base := Atlas.morphism (regular m)

theorem read_z (m : ℕ) :
    read (powerMap m) (U := ⊤) (Z := ⊤) (fun _ _ ↦ trivial) z = z ^ m := by
  apply Subtype.ext
  funext w
  rfl

def input := principal base ⊤ (liftUnit regZ)
def output (m : ℕ) := principal base ⊤ (liftUnit (global_pow regZ m))

theorem isPull (m : ℕ) : IsPull (powerMap m) input (output m) :=
  pull_global regZ (global_pow regZ m) (read_z m)

theorem input_divisor : toWeil Atlas.line.manifold input = single point := divisor_z

theorem output_divisor (m : ℕ) : toWeil Atlas.line.manifold (output m) = m • single point := by
  change Principal.divisor Atlas.line.manifold (liftUnit (global_pow regZ m)) = _
  rw [lift_pow regZ,divisor_pow,divisor_z]

theorem power_map (m : ℕ) :
    IsPull (powerMap m) input (output m) ∧ toWeil Atlas.line.manifold input = single point ∧
      toWeil Atlas.line.manifold (output m) = m • single point :=
  ⟨isPull m,input_divisor,output_divisor m⟩

theorem distinction (hm : 2 ≤ m) :
    (powerMap m).val.base ⁻¹' point.val = point.val ∧
      toWeil Atlas.line.manifold (output m) ≠ single point := by
  constructor
  · ext w
    let z : ℂ := w
    change z ^ m = 0 ↔ z = 0
    exact pow_eq_zero_iff (by omega)
  rw [output_divisor]
  intro e
  have he := congrArg (fun D : Weil.Divisor base ↦ D.val point) e
  change m • (single point).val point = (single point).val point at he
  rw [single_apply,ite_eq_left rfl,nsmul_eq_mul,mul_one] at he
  omega

end Power

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
