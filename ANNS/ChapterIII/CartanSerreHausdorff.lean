module

public import ANNS.ChapterIII.CartanSerreFinite
public import ANNS.ChapterIII.CartanSerreQuotient

/-! # ANNS III.2.174. Intrinsic topology and the quotient topology on Cartan–Serre cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Grauert (moduleSupport)
open ThickModel
variable {M : SheafOfModules.{0} (structureSheaf R)}

/-- The intrinsic complex vector space topology, independent of a presentation. -/
abbrev topology (M : SheafOfModules.{0} (structureSheaf R)) (q : ℕ) :
    TopologicalSpace (cohomology R M q) :=
  let _ := scalarModule M R.scalar q
  moduleTopology ℂ (cohomology R M q)

theorem finite_hausdorff_of_support (h : IsComplexSpace R) (m : Coherent M)
    (k : IsCompact (moduleSupport M)) (q : ℕ) :
    let _ := scalarModule M R.scalar q
    let _ := topology M q
    FiniteDimensional ℂ (cohomology R M q) ∧ T2Space (cohomology R M q) := by
  let _ := scalarModule M R.scalar q
  let d : FiniteDimensional ℂ (cohomology R M q) := finite_of_support h m k q
  exact ⟨d, module_hausdorff (cohomology R M q)⟩

/-- Cartan–Serre on the original complex space, without a reducedness hypothesis. -/
theorem finite_hausdorff (h : IsComplexSpace R) [CompactSpace R.space] (m : Coherent M) (q : ℕ) :
    let _ := scalarModule M R.scalar q
    let _ := topology M q
    FiniteDimensional ℂ (cohomology R M q) ∧ T2Space (cohomology R M q) :=
  finite_hausdorff_of_support h m (Oka.Grauert.support_closed M).isCompact q

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
variable [IsUniformAddGroup E] [PolynormableSpace ℂ E]
variable [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [ContinuousSMul ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
variable [PolynormableSpace ℂ F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- In any algebraic Fréchet model of the cohomology this is exactly the quotient topology. -/
theorem comparison_quotient (h : IsComplexSpace R) [CompactSpace R.space] (m : Coherent M)
    (q : ℕ) (b : E →L[ℂ] F) :
    let _ := scalarModule M R.scalar q
    let _ := topology M q
    ∀ e : (F ⧸ b.range) ≃ₗ[ℂ] (cohomology R M q),
      IsClosed (b.range : Set F) ∧ T2Space (F ⧸ b.range) ∧
        Topology.IsQuotientMap (fun x : F ↦ e (b.range.mkQ x)) := by
  let _ := scalarModule M R.scalar q
  let : FiniteDimensional ℂ (cohomology R M q) := finite h m q
  exact fun e ↦ quotient_model b e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
