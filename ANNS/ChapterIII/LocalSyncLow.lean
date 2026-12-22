module

public import ANNS.ChapterIII.LocalBlowCenterSequence
public import ANNS.ChapterIII.ResolutionDimension
public import ANNS.ChapterIII.UpperLocalDimension

/-! # III.2.72. Points that need no synchronization -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened

variable {R : LocRingSpC}

open Dimension
open scoped Topology ENat
variable {C D : LocalBlowups.Chart (singular R)} {U : Opens R.space}

/-- The dimension estimate is pointwise and includes exceptional fibers. -/
theorem dimension_bound (h : IsComplexSpace R) (a : Good C) (y : C.top.space) :
    localDim C.top y ≤ localDim R (C.map.val.base y) := by
  have t := (C.map.val.base.hom.continuous.continuousAt (x := y)).eventually
    (dimension_near h (C.map.val.base y))
  obtain ⟨z,hz,hc,hd⟩ := ((mem_closure_iff_frequently.mp (C.dense y)).and_eventually
    ((eventually_mem_set.mpr (Principal.component_mem a.smooth y)).and t)).exists
  rw [manifold_component a.smooth hc,Integration.dimension_off C.proper hz,← Dimension.open_eq C.incl]
  exact hd

theorem no_pair_low (h : IsComplexSpace R) (a : Good C)
    (l : ∀ x ∈ U, x ∈ singular R → localDim R x ≤ 1) : ¬ CenterPair U C D := by
  rintro ⟨y,t,u,v,_⟩
  exact (not_le_of_gt v) ((dimension_bound h a y).trans (l _ t u))

theorem low_agreement (h : IsComplexSpace R) (a : Good C) (b : Good D)
    (l : ∀ x ∈ U, x ∈ singular R → localDim R x ≤ 1) (p : U ≤ D.region) :
    ¬ Failure U C D := fun w => no_pair_low h a l (w.center_pair a b p)

namespace Sequence
variable (z : FiniteTests.Sequence R)

/-- Only high-dimensional singular points need a recurrence argument. -/
theorem extract_high (h : IsComplexSpace R)
    (a : ∀ x ∈ singular R, 1 < localDim R x → ∀ f : ℕ → ℕ, StrictMono f →
      ∃ U : Opens R.space, x ∈ U ∧
        ∀ N : ℕ, ∃ m n, N ≤ m ∧ m < n ∧ ¬ z.Disagree U (f m) (f n)) :
    Nonempty z.LimitData := by
  apply z.extract_of_recurrence h
  intro x hx f hf
  by_cases b : 1 < localDim R x
  · exact a x hx b f hf
  obtain ⟨U,hu,d⟩ := formula_161 h x
  obtain ⟨V,hv,k⟩ := window h (isCompact_singleton (x := x))
  obtain ⟨M,t⟩ := eventually_atTop.1 (z.eventually_covers _ k)
  have l : ∀ y ∈ (U ⊓ V : Opens R.space), y ∈ singular R → localDim R y ≤ 1 :=
    fun y hy _ => (d y hy.1).trans (le_of_not_gt b)
  have sub (i : ℕ) (e : M ≤ i) : U ⊓ V ≤ (z.atIndex (f i)).region :=
    fun _ hy => t _ (e.trans (hf.id_le i)) (subset_closure hy.2)
  refine ⟨U ⊓ V,⟨hu,hv (mem_singleton _)⟩,fun N => ?_⟩
  let m := max M N
  have e : M ≤ m := le_max_left _ _
  refine ⟨m,m+1,le_max_right _ _,Nat.lt_succ_self _,?_⟩
  exact not_or.mpr ⟨low_agreement h (z.good _) (z.good _) l (sub _ (e.trans (Nat.le_succ _))),
    low_agreement h (z.good _) (z.good _) l (sub _ e)⟩

/-- For these spaces the choice of the log resolutions on the exhaustion
is completely arbitrary. The smooth part has no dimension bound. -/
theorem arbitrary_low (h : IsComplexSpace R)
    (l : ∀ x ∈ singular R, localDim R x ≤ 1) : Nonempty z.LimitData :=
  z.extract_high h fun x hx b => ((not_le_of_gt b) (l x hx)).elim

end Sequence

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
