module

public import ANNSUedaBridge.SchroederSections
public import ANNSUedaBridge.NeighborhoodPicRestriction

/-! # ANNS IV.7.3. The Ueda line in the kernel of (305). -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

open AnalyticPicard

def comparisonAtlas : Atlas S.center := Atlas.ofLine S.comparison S.scaled.covers

def comparisonClass : Picard S.center := S.comparisonAtlas.classOf

theorem comparisonClass_trivial :
    S.comparisonClass = 1 ↔ S.germ.Linearizable :=
  S.comparisonAtlas.class_eq_one.trans
    (S.proposition_4_7_2.2.symm.trans S.proposition_4_7_2.1.symm)

theorem kernel (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) :
    S.comparisonClass ∈ (rho S.center).ker :=
  (rho_ker S.comparisonAtlas).mpr ⟨S.formalFrame hu ha⟩

/-- Proposition IV.7.3 with the formal line class and an explicit analytic kernel element.
Groups of line bundles are written multiplicatively. -/
theorem proposition_4_7_3 (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) :
    S.comparison.formalClass S.scaled.covers = 1 ∧
    (∃ s : S.comparison.CompatibleSections S.center,
      (∀ i, (s.jet 0).part i = 1) ∧ ∀ n, (s.jet n).Generates) ∧
    S.comparisonClass ∈ (rho S.center).ker ∧
    (¬ S.germ.Linearizable → S.comparisonClass ≠ 1 ∧ ¬ Line.FPLB S.center) :=
  ⟨S.formal_trivial hu ha,⟨S.formalSections hu ha,S.normalization hu ha,S.all_jets hu ha⟩,
    S.kernel hu ha,fun hn => ⟨S.comparisonClass_trivial.not.mpr hn,S.fails_fplb hu ha hn⟩⟩

theorem irrational_kernel {θ : ℝ} (hθ : Irrational θ)
    (he : S.μ = Complex.exp ((2*Real.pi*θ:ℝ) * Complex.I)) :
    S.comparisonClass ∈ (rho S.center).ker ∧
    (¬ S.germ.Linearizable → S.comparisonClass ≠ 1 ∧ ¬ Line.FPLB S.center) := by
  have h : S.μ = rot θ := he.trans (rot_real θ).symm
  have hu : ‖S.μ‖ = 1 := by rw [h,rot_norm]
  have hn : Aperiodic S.μ := by rw [h];exact (irrational_iff _).mpr hθ
  exact (S.proposition_4_7_3 hu hn).2.2

theorem CremerSuspension.kernel_witness {S : Data} (h : S.CremerSuspension) :
    S.comparisonClass ∈ (rho S.center).ker ∧ S.comparisonClass ≠ 1 ∧
    ¬ Injective (rho S.center) :=
  ⟨S.kernel h.unit h.aperiodic,S.comparisonClass_trivial.not.mpr h.nonlinear,
    fplb_iff.not.mp h.fails⟩

end Data

end
end ANNS.ChapterIV.Suspension
