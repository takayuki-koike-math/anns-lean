module

public import Oka.NormalizeModificationLocus
public import Oka.NormalizeUniqueness

/-! A finite modification from a normal space is a normalization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

include h in
theorem IsModification.normalization (n : Normal B) (k : ∀ x, (Fiber j x).Finite) :
    IsNormalization u where
  target := h.target
  source := h.source
  normal := n
  proper := h.proper
  onto := h.onto
  finite := ⟨k,fun _ _ e => neighbourhood h.proper e⟩
  dense := h.dense_regular_part
  regular := h.chart (fun _ i => regular_normal i) (fun x _ => k x)

/-- This characterization permits an arbitrary dense open set, with dense
inverse image. It need not be the regular locus or have analytic complement. -/
theorem normalization_iff_modification :
    IsNormalization u ↔ IsModification u ∧ Normal B ∧ ∀ x, (Fiber j x).Finite :=
  ⟨fun t => ⟨t.modification,t.normal,t.finite.finite⟩,fun t => t.1.normalization t.2.1 t.2.2⟩
end Oka.Grauert.Normalize
