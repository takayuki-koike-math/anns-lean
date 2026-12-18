module

public import Oka.DiscreteSupportLengths
public import Oka.ExceptionalStalks
public import Oka.FibreDimensionLocalRing
public import Oka.AnalyticSpaceAnnihilatorSupport
public import Oka.AnalyticSpaceAdicPoint
public import Oka.AnalyticDimensionThrough
public import Oka.AnalyticDimensionUnion

/-! Finite-dimensionality of a coherent stalk is equivalent to isolation in its support, including points off the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DiscreteSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing StalkModule LocalRank AnalyticDimension
variable {Y : AnalyticSpace} {N : SheafOfModules.{0} Y.R} {y : Y} {n k : ℕ}

open BaseChange FibreDimension

theorem power_zero (m : N.IsFiniteType) (hd : FiniteDimensional ℂ (G Y.scalars N y))
    (l : Module.finrank ℂ (G Y.scalars N y) ≤ n) :
    powers Y.T Y.scalars N y n = ⊥ := by
  let _ := structureAt Y.scalars N y
  apply le_bot_iff.mp
  intro x u
  change x ∈ (⊥ : Submodule (Y.LocalRing y) (G Y.scalars N y))
  rw [← Exceptional.annihilation Y.scalars N y Y.T Y.atlas m hd]
  exact Exceptional.decreasing _ _ l u

theorem zero_dimension (m : Coherent Y.R N)
    (t : powers Y.T Y.scalars N y n = ⊥) :
    localDim Y.A (moduleSupport N) y ≤ 0 := by
  have i : (thickPoint y n).ideal y ≤ (annihilator m).ideal y := by
    let _ := structureAt Y.scalars N y
    change (pointIdeal y).ideal y ^ (n+1) ≤ equations N y
    rw [pointIdeal_here]
    intro a ha
    apply (StalkAnnihilator.mem_iff Y.scalars a).mpr
    intro x
    have l : a ∈ maximal Y.T y ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) ha
    have u : a • x ∈ (maximal Y.T y ^ n • (⊤ : Submodule (Y.LocalRing y) (G Y.scalars N y))) :=
      Submodule.smul_mem_smul l Submodule.mem_top
    have k : a • x ∈ powers Y.T Y.scalars N y n := u
    rw [t] at k
    exact k
  rw [← annihilator_locus m,closed_dimension]
  apply (quotient_le i).trans
  rw [← closed_dimension,thick_locus,localDim_singleton Y.atlas]

theorem finite_iff (m : Coherent Y.R N) :
    FiniteDimensional ℂ (G Y.scalars N y) ↔ localDim Y.A (moduleSupport N) y ≤ 0 :=
  ⟨fun hd => zero_dimension m (power_zero m.1 hd le_rfl),
    fun u => Exceptional.finite Y.scalars Y.T Y.atlas (RingHom.ext Y.reduce_constant) m y
      ((AnalyticDimension.isolated_iff Y.atlas
        (support_analytic_thickening Y.T Y.atlas m) y).mpr u)⟩
end Oka.Grauert.DiscreteSupport
