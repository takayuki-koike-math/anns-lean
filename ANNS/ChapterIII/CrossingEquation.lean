module

public import ANNS.ChapterIII.NormalCrossings
public import ANNS.ChapterIII.CrossingExponents

/-! # ANNS III.2.69. Reduced zero locus in a chart and its radical germ ideal. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Principal

def coordSection (p : D) (i : Fin n) : Sections (model D).space ⊤ :=
  (show Sections (model D).space ⊤ from coord D i) - (model D).scalar (p.val i)

theorem coord_germ (p : D) (i : Fin n) :
    globalGerm (model D) p (coordSection p i) = parameter p i := by
  rw [coordSection,map_sub];rfl

theorem coord_value_at (p q : D) (i : Fin n) :
    (model D).germValue q (globalGerm (model D) q (coordSection p i)) = q.val i - p.val i := by
  rw [coordSection,map_sub,map_sub,coord_value]
  exact congrArg (q.val i - ·) (scalar_value (model D) q _)

def reduced (p : D) (s : Finset (Fin n)) : Along.Family (model D) :=
  Along.Family.ofSection _ (∏ i ∈ s, coordSection p i)

theorem reduced_germ (p : D) (s : Finset (Fin n)) :
    (reduced p s).germ p = ∏ i ∈ s, parameter p i := by
  change globalGerm (model D) p (∏ i ∈ s, coordSection p i) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ coord_germ p i

theorem reduced_zeros (p q : D) (s : Finset (Fin n)) :
    q ∈ zeros (reduced p s) ↔ ∃ j ∈ s, q.val j = p.val j := by
  change ¬IsUnit (globalGerm (model D) q (∏ i ∈ s, coordSection p i)) ↔ _
  refine ((model D).germValue_eq_zero q (globalGerm (model D) q
    (∏ i ∈ s, coordSection p i))).symm.trans ?_
  rw [map_prod,map_prod,Finset.prod_eq_zero_iff]
  simp only [coord_value_at,sub_eq_zero]

variable {i : model D ⟶ R} {p : D} {s : Finset (Fin n)} {F : Along.Family R}

theorem InChart.radical (ha : InChart (zeros F) i p s) :
    (Ideal.span {(pullFamily i F).germ p}).radical =
      (Ideal.span {∏ j ∈ s, parameter p j}).radical := by
  have h := example_2_31_i (example_2_3_domain D)
  rw [← reduced_germ,← zeros_ideal h,← zeros_ideal h,← germIdeal_eq,← germIdeal_eq]
  apply congrArg (germIdeal (model D) p)
  apply setGerm_eq.mpr
  rw [pull_zeros]
  filter_upwards [ha] with q hq
  exact hq.trans (reduced_zeros p q s).symm

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
