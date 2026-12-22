module

public import ANNS.ChapterIII.OhsawaPatchBounds

/-! # ANNS III.2.193(i). A bounded strict subharmonic potential for the specified end metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
open QConvexity.Flatten
variable {a r c : ℝ}

theorem exercise_2_193_i [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
    [NoncompactSpace X] (p : 1 ≤ n) (h : EndTrace g) : BoundedTrace g := by
  obtain ⟨φ,a,r,M,c,d,m,v,k,pc,e⟩ := h
  obtain ⟨t,u,w⟩ := exists_between v
  obtain ⟨ψ,l,s,pl,j⟩ := compact_trace g p k
  obtain ⟨B,pB,z⟩ := cap_bounds g d s w k
  have dv := real_post d (smooth a)
  have df := cap_smooth d s t r
  have j₀ := mul_pos (first_pos u) pc
  let q := (B+l)/(deriv (QConvexity.Flatten.cut a) t*c)
  have pq : 0 < q := div_pos (add_pos_of_nonneg_of_pos pB pl) j₀
  refine ⟨_, B + q * QConvexity.Flatten.cut a M,l,real_add df (real_smul dv q),?_,pl,?_⟩
  · intro x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    refine (abs_add_le _ _).trans (add_le_add (z x).1 ?_)
    rw [abs_mul,abs_of_pos pq,abs_of_nonneg (nonnegative _ _)]
    exact mul_le_mul_of_nonneg_left (monotone a (m x)) pq.le
  intro x
  rw [trace_sum g df (real_smul dv q),trace_scale g dv]
  by_cases hx : φ x < t
  · rw [trace_local g (cap_left d w hx ψ)]
    exact (j x (hx.trans w).le).trans
      (le_add_of_nonneg_right (mul_nonneg pq.le (flatten_nonneg g d pc e x)))
  have lq := mul_le_mul_of_nonneg_left (flatten_lower g d pc e u (not_lt.mp hx)) pq.le
  have hq : q * (deriv (QConvexity.Flatten.cut a) t*c) = B+l := div_mul_cancel₀ _ j₀.ne'
  rw [hq] at lq
  linarith [(abs_le.mp (z x).2).1]

open GraphCore HodgeVolume L2Existence MeasureTheory

theorem end_top_solution [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
    [NoncompactSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X] {i : ℕ}
    (hcpl : g.Complete) (hg : g.Kahler) (h : EndTrace g) (s : n = i+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : L2Forms g (flatLine b) (i+1) (i+1),
      ∃ u : L2Forms g (flatLine b) (i+1) i,
        (u,v) ∈ (dolbeault g (flatLine b) (i+1) i).graph ∧ ‖u‖ ≤ C * ‖v‖ := by
  exact exercise_2_193_ii g hcpl hg (exercise_2_193_i g (by omega) h) s

end ANNS.ChapterIII.Ohsawa.Hartogs

