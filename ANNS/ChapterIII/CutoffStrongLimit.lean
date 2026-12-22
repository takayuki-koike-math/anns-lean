module

public import ANNS.ChapterIII.HermitianExhaustion

/-! # ANNS III.2.107. Strong convergence of cutoffs on L² and on the sum of two adjacent degrees -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace Exhaustion

variable {g} (E : Exhaustion g P)

def action (p q : ℕ) (i : ℕ) := scalarMap g h (E.terms i).toMultiplier p q

theorem contraction (i : ℕ) (v : L2Forms g h p q) : ‖E.action h p q i v‖ ≤ ‖v‖ := by
  refine (embed_dense g h p q).induction_on v
    (isClosed_le (E.action h p q i).continuous.norm continuous_norm) ?_
  intro u
  rw [action,scalarMap_apply]
  have hb (x : X) : ‖(E.terms i).toMultiplier.val x‖ ≤ (1 : ℝ) := by
    change ‖((E.terms i).val x : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (E.unit i x).1]
    exact (E.unit i x).2
  simpa only [one_mul] using scalarTest_bound g h (E.terms i).toMultiplier.smooth zero_le_one hb u

theorem fixes (u : Tests P p q) :
    ∀ᶠ i in atTop, E.action h p q i (embed g h p q u) = embed g h p q u := by
  obtain ⟨K,hk,hu⟩ := test_compact u
  filter_upwards [E.exhaust K hk] with i hi
  rw [action,scalarMap_apply]
  apply congrArg (embed g h p q)
  refine tests_ext g h fun x ↦ ?_
  rw [scalarTest_point]
  by_cases hx : x ∈ K
  · simp only [Cutoff.toMultiplier,hi x hx,Complex.ofReal_one,one_smul]
  rw [zero_outside g h (u := u) hu hx,smul_zero]

theorem strong (v : L2Forms g h p q) :
    Tendsto (fun i ↦ E.action h p q i v) atTop (𝓝 v) := by
  refine _root_.Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨u,hu⟩ := (embed_dense g h p q).exists_dist_lt v (half_pos hε)
  filter_upwards [E.fixes h u] with i hi
  apply lt_of_le_of_lt (dist_triangle _ (E.action h p q i (embed g h p q u)) _)
  rw [dist_eq_norm,← map_sub]
  refine lt_of_le_of_lt (add_le_add_left (E.contraction h i _) _) ?_
  rw [hi,← dist_eq_norm,dist_comm (embed g h p q u) v]
  linarith

open WithLp

theorem strong_both {l : ℕ} (v : Join (L2Forms g h p q) (L2Forms g h k l)) :
    Tendsto (fun i ↦ both (E.action h p q i) (E.action h k l i) v) atTop (𝓝 v) :=
  ((prodContinuousLinearEquiv 2 ℂ _ _).symm.continuous.tendsto v.ofLp).comp
    ((E.strong h v.ofLp.1).prodMk_nhds (E.strong h v.ofLp.2))

end Exhaustion

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
