module

public import ANNS.ChapterIII.DiagonalSystems
public import ANNS.ChapterIII.SmoothAnalyticGerm
public import ANNS.ChapterIII.LocalComplexModel

/-! # III.2.55 on a complex domain with diagonal hypersurfaces

The trace conditions are analytic on the actual vanishing space. Their
images are identified with the intersections in the ambient domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Set Filter TopologicalSpace ANNS.ChapterII.Ringed
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Diagonal

open ANNS.ChapterIII.ComplexTangent Triangulations.DiagonalPower

variable {k m : ℕ} (V : Opens (H k)) (n : Fin k → ℕ)

def locus (a : Fin k → ℂ) (c : ℂ) : Set V :=
  {x | (∑ i, a i * x.val i ^ n i) = c}

abbrev ideal (a : Fin k → ℂ) (c : ℂ) :=
  vanishing (Atlas.domain V).object (locus V n a c)

theorem analytic (a : Fin k → ℂ) (c : ℂ) :
    AnalyticSubset (Atlas.domain V).object (locus V n a c) := by
  apply Branches.analytic_all.mpr
  intro (x : V)
  let f := fun y : H k => (∑ i, a i * y i ^ n i) - c
  apply Branches.of_good_single (L := Atlas.domain V) (g := fun y => f y.val)
  · apply (Atlas.domain_iff (u := f) (fun _ => rfl)).mpr
    change AnalyticAt ℂ (fun y : H k => (∑ i, a i * y i ^ n i) - c) x.val
    refine AnalyticAt.sub ?_ analyticAt_const
    refine Finset.analyticAt_fun_sum _ (f := fun i (y : H k) => a i * y i ^ n i) ?_
    intro i _
    have hi : AnalyticAt ℂ (fun y : H k => y i) x.val :=
      (analyticAt_pi_iff (f := fun j (y : H k) => y j)).mp analyticAt_id i
    exact analyticAt_const.mul (hi.pow _)
  exact Eventually.of_forall fun _ => sub_eq_zero.symm

def trace (a : Fin k → ℂ) (c : ℂ) (b : Fin k → ℂ) (d : ℂ) :
    Set (ideal V n a c).base :=
  (ideal V n a c).j ⁻¹' locus V n b d

theorem trace_analytic (a : Fin k → ℂ) (c : ℂ) (b : Fin k → ℂ) (d : ℂ) :
    AnalyticSubset (ideal V n a c).object (trace V n a c b d) :=
  analytic_preimage (analytic V n b d) (ideal V n a c).inclusionMap

theorem trace_image (a : Fin k → ℂ) (c : ℂ) (b : Fin k → ℂ) (d : ℂ) :
    (ideal V n a c).j '' trace V n a c b d = locus V n a c ∩ locus V n b d := by
  have hs := support_vanishing (analytic V n a c)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hs.le y.property,hy⟩
  rintro ⟨ha,hb⟩
  exact ⟨⟨x,hs.ge ha⟩,hb,rfl⟩

/-- The original nested conclusion, without analyticity or detection
hypotheses on the equations. Coefficients are unrestricted. -/
theorem theorem_2_55 (hn : ∀ i, 0 < n i) (a : Fin k → ℂ) (c : ℂ)
    (b : Fin m → Fin k → ℂ) (d : Fin m → ℂ) :
    AnalyticSubset (Atlas.domain V).object (locus V n a c) ∧
    (∀ j, AnalyticSubset (ideal V n a c).object (trace V n a c (b j) (d j))) ∧
    Triangulates (locus V n a c)
      (fun j => (ideal V n a c).j '' trace V n a c (b j) (d j)) := by
  refine ⟨analytic V n a c,fun _ => trace_analytic V n a c _ _,?_⟩
  have eq : (fun j => (ideal V n a c).j '' trace V n a c (b j) (d j)) =
      (fun j => locus V n a c ∩ locus V n (b j) (d j)) :=
    funext fun _ => trace_image V n a c _ _
  rw [eq]
  exact ambient_system V.isOpen hn a c b d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Diagonal
