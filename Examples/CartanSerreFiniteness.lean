import ANNS.ChapterIII.CartanSerreFiniteness

/- Every cohomology group is the one of II.3.61, and every scalar comes from R.scalar. -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre

variable {R : LocRingSpC} (h : IsComplexSpace R)
variable {M : SheafOfModules.{0} (structureSheaf R)} (m : Coherent M) (q : ℕ)
include h m

example [CompactSpace R.space] :
    let _ := scalarModule M R.scalar q
    let _ := topology M q
    FiniteDimensional ℂ ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) ∧
      T2Space ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  theorem_2_174 h m q

example (k : IsCompact (Oka.Grauert.moduleSupport M)) :
    let _ := scalarModule M R.scalar q
    FiniteDimensional ℂ ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  finite_of_support h m k q

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
variable [IsUniformAddGroup E] [PolynormableSpace ℂ E]
variable [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [ContinuousSMul ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
variable [PolynormableSpace ℂ F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F]

example [CompactSpace R.space] (b : E →L[ℂ] F) :
    let _ := scalarModule M R.scalar q
    ∀ e : (F ⧸ b.range) ≃ₗ[ℂ] (cohomology R M q),
      topology M q = TopologicalSpace.coinduced (fun x : F ↦ e (b.range.mkQ x)) inferInstance :=
  let _ := topology M q
  fun e ↦ (comparison_quotient h m q b e).2.2.isCoinducing.eq_coinduced
