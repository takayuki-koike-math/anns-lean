module

public import ANNS.ChapterIII.ExhaustionLevels
public import ANNS.ChapterIII.PshManifoldAgreement

/-! # ANNS III.2.150–151. Simultaneous local extensions and strong 1-convexity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1640000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Plurisubharmonic Plurisubharmonic.Space Potentials
open scoped Topology ContDiff
variable {U V : Opens R.space} {Z : Set R.space} {D : Set T.space}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) {f : R ⟶ T}

/-- Definition III.2.151 for q = 1. Smoothness on the whole space and
    the strict Levi condition on the complement use the regularities of
    Definitions III.2.150 and 151, respectively. -/
def StronglyOneConvex {R : LocRingSpC} (h : IsComplexSpace R) : Prop :=
  ∃ v : R.space → ℝ, CkOn (base h) ∞ v univ ∧ Exhausts v ∧
    ∃ K : Set R.space, IsCompact K ∧ CkStrictOn (base h) 2 v Kᶜ

def StronglyOneComplete {R : LocRingSpC} (h : IsComplexSpace R) : Prop :=
  ∃ v : R.space → ℝ, CkOn (base h) ∞ v univ ∧ Exhausts v ∧ CkStrictOn (base h) 2 v univ

/-- The properties in (222). The function itself is smooth and both
    Levi conditions are tested on C² extensions on the reduction. -/
structure Normalized (h : IsComplexSpace R) (Z : Set R.space) (v : R.space → ℝ) : Prop where
  smooth : CkOn (base h) ∞ v univ
  psh : CkPshOn (base h) 2 v univ
  strict : CkStrictOn (base h) 2 v Zᶜ
  exhausts : Exhausts v
  nonneg : ∀ x, 0 ≤ v x
  zero : ∀ x, v x = 0 ↔ x ∈ Z

theorem Normalized.convex {h : IsComplexSpace R} {v : R.space → ℝ}
    (u : Normalized h Z v) (t : IsCompact Z) : StronglyOneConvex h :=
  ⟨v,u.smooth,u.exhausts,Z,t,u.strict⟩

theorem Normalized.continuous {h : IsComplexSpace R} {v : R.space → ℝ}
    (u : Normalized h Z v) : Continuous v :=
  continuous_iff_continuousAt.mpr fun x => CkAt.cont (u.smooth x trivial)

theorem manifold (m : IsComplexManifold R) :
    StronglyOneConvex (example_2_31_i m) ↔
    ∃ v : R.space → ℝ, m.chart.atlas.RealCOn ∞ v univ ∧ Exhausts v ∧
      ∃ K : Set R.space, IsCompact K ∧ m.chart.atlas.StrictPshOn (Plane.ofReal v) Kᶜ := by
  let := m.hausdorff
  constructor
  · rintro ⟨v,s,e,L,t,d⟩
    exact ⟨v,(manifold_Ck m isOpen_univ).mp s,e,L,t,
      ((manifold_Ck_strict m t.isClosed.isOpen_compl).mp d).2⟩
  rintro ⟨v,s,e,L,t,d⟩
  have a : CkOn (base (example_2_31_i m)) ∞ v univ :=
    (manifold_Ck m isOpen_univ).mpr s
  have b : CkOn (base (example_2_31_i m)) 2 v Lᶜ :=
    fun x _ => Extends.mono (a x trivial) (fun _ _ _ k => ContDiffOn.of_le k (by simp))
  exact ⟨v,a,e,L,t,(manifold_Ck_strict m t.isClosed.isOpen_compl).mpr
    ⟨(manifold_Ck m t.isClosed.isOpen_compl).mp b,d⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
