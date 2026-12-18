module

public import Oka.AnalyticSpaceImageFiniteTests
public import Oka.NormalizeBranchContraction
public import Oka.NormalizeExistence

/-! The normalization as a finite proper map of analytic spaces and the vanishing of its image ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Normalize


namespace Normalization
variable {X : Type} [TopologicalSpace X] {A : Functions X} {p : X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (a : Atlas A)

def space : AnalyticSpace :=
  let _ := Normalize.second a
  ofReduced (Normalize.atlas a)

def map : space a ⟶ ofReduced a :=
  let _ := Normalize.second a
  ofMap (Normalize.atlas a) a (projectionMap A)

theorem proper : IsProperMap (map a).base := (normalization a).proper

theorem finite : FiniteOver (map a).base := (normalization a).finite

theorem onto : Function.Surjective (map a).base := (normalization a).onto

theorem at_branch (w : Points A p) : (map a).atPoint w.val (show (map a).base w.val = p
    from w.property) = branchMap w :=
  (BaseChange.along (map a) p w).symm

theorem image_zero (p : X) : ProperImage.equations (map a) p = ⊥ := by
  apply eq_bot_iff.mpr
  intro r h
  apply branch_detects a
  intro w
  rw [map_zero,← at_branch a]
  exact (ProperImage.over (map a) (proper a) r).mp h _ _

theorem contraction_iff (I : Ideal (baseStalk A p)) (b : baseStalk A p) :
    b ∈ ProperImage.contraction (map a) p I ↔
      ∀ w : Points A p, branchMap w b ∈ I.map (branchMap w) := by
  rw [ProperImage.contraction_iff]
  constructor
  · intro t w
    rw [← at_branch a]
    exact t _ _
  intro t x e
  let w : Points A p := ⟨x,e⟩
  have k := t w
  rw [← at_branch a] at k
  exact k
end Normalization
end Oka.Grauert.AnalyticSpace
