module

public import ANNS.ChapterIII.AnnularIntersection
public import ANNS.ChapterII.ContinuousAtlasTensor

/-! # ANNS III.2.25. Clutching on the two disks with transition g from the w-frame to the z-frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass


abbrev Line := TopCat.of (Space 1)

abbrev Ann := AnnularExponential.domain

abbrev WindMap := C(Ann, ℂˣ)

def branch {E : Type} [TopologicalSpace E] [One E] (e : E)
    (f : C(Ann,E)) (i : Fin 2) (x : Space 1) :=
  if i = 1 then onOverlap f x else e

theorem branch_cont {E : Type} [TopologicalSpace E] [One E] (e : E)
    (f : C(Ann,E)) (i : Fin 2) :
    ContinuousOn (branch e f i) overlap := by
  unfold branch
  by_cases h : i = 1
  · simp only [h]
    exact onOverlap_cont _
  · simp only [ite_eq_right h]; exact continuousOn_const

theorem overlap_le {i j : Fin 2} (h : i ≠ j) :
    (small i : Set (Space 1)) ∩ small j ⊆ overlap := by
  intro x hx
  have ht : ∀ i j : Fin 2, i ≠ j → (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by decide
  rcases ht i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hx
  · exact ⟨hx.2,hx.1⟩

def clutch (g : WindMap) : Cocycle (Fin 2) (Space 1) ℂˣ where
  U i := small i
  isOpen_U i := (small i).isOpen
  cover := small_cover
  transition i j x := branch 1 g i x / branch 1 g j x
  continuousOn_transition i j := by
    by_cases h : i = j
    · subst j; simp only [div_eq_mul_inv,mul_inv_cancel]; exact continuousOn_const
    simp only [div_eq_mul_inv]
    exact ((branch_cont 1 g i).mul (branch_cont 1 g j).inv).mono (overlap_le h)
  cocycle _ _ _ _ _ _ _ := div_mul_div_cancel _ _ _

theorem clutch_transition (g : WindMap) (z : Ann) :
    (clutch g).transition 1 0 (annulusMap z) = g z := by
  change branch 1 g 1 (annulusMap z) / branch 1 g 0 (annulusMap z) = _
  simp [branch,onOverlap_eq]


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
