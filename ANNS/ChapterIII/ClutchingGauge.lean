module

public import ANNS.ChapterIII.AnnularTransition

/-! # ANNS III.2.25. Gauge equivalence with the two-chart cocycle -/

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

namespace PairFrames

variable {c : Data ι} (f : PairFrames c)

theorem read_eq (i j : Fin 2) {x : Space 1} (hi : x ∈ small i) (hj : x ∈ small j)
    {a : ι} (ha : x ∈ c.U a) :
    (clutch f.transition).transition i j x = f.read i a x / f.read j a x := by
  by_cases h : i = j
  · subst j; rw [(clutch _).transition_self _ hi,div_eq_mul_inv,mul_inv_cancel]
  have hx := overlap_le h (show x ∈ (small i : Set (Space 1)) ∩ small j from ⟨hi,hj⟩)
  have ht : ∀ i j : Fin 2, i ≠ j → (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by decide
  rcases ht i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f.read_overlap hx ha
  · rw [(clutch f.transition).transition_inverse 1 0 hj hi,f.read_overlap hx ha,inv_div]

def changeData : Change c (clutch f.transition) (ι × Fin 2) where
  W p := c.U p.1 ∩ small p.2
  opened p := (c.isOpen_U p.1).inter (small p.2).isOpen
  cover x := by
    obtain ⟨a,ha⟩ := c.cover x
    obtain ⟨i,hi⟩ := small_cover x
    exact ⟨(a,i),ha,hi⟩
  l := Prod.fst
  r := Prod.snd
  left _ := Set.inter_subset_left
  right _ := Set.inter_subset_right
  ψ p := f.read p.2 p.1
  cont p := (f.cont _ _).mono (fun _ hx ↦ ⟨hx.2,hx.1⟩)

theorem compatible : f.changeData.Compatible := by
  intro a b x ha hb
  change f.read a.2 a.1 x * c.transition a.1 b.1 x * (f.read b.2 b.1 x)⁻¹ =
    (clutch f.transition).transition a.2 b.2 x
  rw [f.relate _ _ _ x ha.2 ha.1 hb.1,f.read_eq _ _ ha.2 hb.2 hb.1,div_eq_mul_inv]

theorem represent : ContinuousAtlas.chern (X := Line) c = classOf f.transition :=
  (chern_eq_iff_gauge (X := Line) _ _).mpr (gauge_of_change f.changeData f.compatible)

end PairFrames


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
