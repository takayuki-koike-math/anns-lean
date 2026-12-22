module

public import ANNSUedaBridge.FlatPeriodic

/-! # ANNS IV.3.5–9. Pointwise suprema in a bounded, possibly discontinuous metric -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace Best.Flat
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open UedaEstimate UedaEstimate.Cech
open ComplexGeometry Sharp
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable {a : Edges U Torus} {f : I → X → ℂ} {g : I → I → X → ℂ} {n : ℕ}
variable (B : Atlas X)

variable {v w : X → ℝ} {R : ℝ}

/-- The factor in the norm of a local coefficient of the n-th power.
No integration or essential supremum is involved. -/
def weighted (w : X → ℝ) (n : ℕ) (f : I → X → ℂ) (i : I) (x : X) :=
  ((w x : ℂ)^n) * f i x

def problemWith (w : X → ℝ) (a : Edges U Torus) (n : ℕ) :
    Problem (I → X → ℂ) (I → I → X → ℂ) where
  exactSet := {g | BddAbove (sizes (doubles U) (weighted w n (fun i => g i.1 i.2))) ∧
    Overlap.SolvableAt B a n g}
  primitive g f := BddAbove (sizes U (weighted w n f)) ∧ Hol B U f ∧
    Overlap.equationAt a n g f
  source f := supNorm U (weighted w n f)
  target g := supNorm (doubles U) (weighted w n (fun i => g i.1 i.2))
  source_nonneg _ _ h := norm_nonneg' h.1
  target_nonneg _ h := norm_nonneg' h.1

theorem weighted_one (n : ℕ) (f : I → X → ℂ) :
    weighted (fun _ => 1) n f = f := by
  funext i x
  simp [weighted]

theorem one_metric (a : Edges U Torus) (n : ℕ) :
    problemWith B (fun _ => 1) a n = problem B a n := by
  simp only [problemWith,problem,edgeSizes,weighted_one]
  rfl

theorem sup_change (d : 0 ≤ R) (e : ∀ x, |w x| ≤ R * |v x|)
    (h : BddAbove (sizes U (weighted v n f))) :
    BddAbove (sizes U (weighted w n f)) ∧
      supNorm U (weighted w n f) ≤ R^n * supNorm U (weighted v n f) := by
  have k : 0 ≤ R^n * supNorm U (weighted v n f) :=
    mul_nonneg (pow_nonneg d _) (norm_nonneg' h)
  have u (i : I) (x : X) (hx : x ∈ U i) :
      ‖weighted w n f i x‖ ≤ R^n * supNorm U (weighted v n f) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_sup h hx) (pow_nonneg d n))
    simp only [weighted,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (e x) n) (norm_nonneg _)
  exact ⟨bounded_sizes k u,sup_le_bound k u⟩

theorem comparison (d : 1 ≤ R) (e : ∀ x, |w x| ≤ R * |v x|)
    (r : ∀ x, |v x| ≤ R * |w x|) (a : Edges U Torus) (n : ℕ) :
    (problemWith B v a n).Comparison (problemWith B w a n) (R^n) where
  one := one_le_pow₀ d
  valid := fun _ hg => ⟨(sup_change (zero_le_one.trans d) r hg.1).1,hg.2⟩
  right := fun _ hg => (sup_change (zero_le_one.trans d) r hg.1).2
  left := fun _ _ _ hf => by
    have z := sup_change (zero_le_one.trans d) e hf.1
    exact ⟨⟨z.1,hf.2⟩,z.2⟩

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
