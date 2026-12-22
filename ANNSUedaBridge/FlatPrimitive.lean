module

public import ANNSUedaBridge.PrimitiveGrowth
public import ANNS.ChapterIII.FiberNormalizedCoboundary
public import ANNS.ChapterIII.FiberPeriodicPrimitive

/-! # ANNS IV.3.5–9. Fixed unitary frames and the exact one-cochains of (289) -/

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

def edgeSizes (U : I → Opens X) (g : I → I → X → ℂ) :=
  sizes (doubles U) (fun i => g i.1 i.2)

/-- Exactness in the ordinary holomorphic complex, boundedness only
on the right-hand side. A primitive counted in the infimum must be bounded. -/
def problem (a : Edges U Torus) (n : ℕ) : Problem (I → X → ℂ) (I → I → X → ℂ) where
  exactSet := {g | BddAbove (edgeSizes U g) ∧ Overlap.SolvableAt B a n g}
  primitive g f := BddAbove (sizes U f) ∧ Hol B U f ∧ Overlap.equationAt a n g f
  source := supNorm U
  target := edgeNorm U
  source_nonneg _ _ h := norm_nonneg' h.1
  target_nonneg _ h := norm_nonneg' h.1

abbrev C (a : Edges U Torus) (n : ℕ) := (problem B a n).C

theorem residual (e : Overlap.equationAt a n g f) (hg : BddAbove (edgeSizes U g)) :
    Residual U (transition (twist a n)) f (edgeNorm U g) := by
  intro i j x hi hj
  rw [twist,transition_power,e i j x hi hj]
  exact norm_le_sup hg (j := (i,j)) (x := x) ⟨hi,hj⟩

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a)

include hu ha in
theorem direct :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (g : I → I → X → ℂ) (f : I → X → ℂ),
      BddAbove (edgeSizes U g) → Hol B U f → Overlap.equationAt a n g f →
        BddAbove (sizes U f) ∧
        Overlap.distanceSequence B (classOf hu a ha) n * supNorm U f ≤ K * edgeNorm U g := by
  obtain ⟨K,k,t⟩ := euclidean B hu (Overlap.coordinates B).larger
  refine ⟨K,k,?_⟩
  intro n g f hg hf e
  have m : 0 ≤ edgeNorm U g := norm_nonneg' hg
  obtain ⟨u,v⟩ := (residual_iff m).mp (residual e hg)
  obtain ⟨p,q⟩ := t _ (twisted ha n) f hf u
  rw [twisted_length hu ha B] at q
  exact ⟨p,q.trans (mul_le_mul_of_nonneg_left v k.le)⟩

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
