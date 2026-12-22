module

public import ANNSUedaBridge.PanelBasis
public import ANNSUedaBridge.PanelComparison

/-! # ANNS IV.2.27. The refinement chosen independently of solutions of the coboundary equations. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

/-- Finitely many basic opens covering C, each subordinate to an equation chart.
The equation itself is chosen only after fixing the basic opens. -/
abbrev Selection (D : Panels C) (A : Cover C J Ω) :=
  {s : Finset D.Key // (∀ a ∈ s,∃ j,(D.basic a : Set X) ⊆ A.domain j) ∧
    ∀ x ∈ C,∃ a : s,x ∈ D.basic a.val}

variable {D : Panels C} {A : Cover C J Ω}
namespace Selection
variable (S : D.Selection A)

abbrev window (a : S.val) := D.basic a.val
abbrev idx (a : S.val) := a.val.1
def chart (a : S.val) := (S.property.1 a.val a.property).choose

theorem subset (a : S.val) : (S.window a : Set X) ⊆ A.domain (S.chart a) :=
  (S.property.1 a.val a.property).choose_spec

theorem le (a : S.val) : S.window a ≤ D.patch (S.idx a) :=
  D.basic_le a.val

def tr (a : S.val) : Opens C :=
  ⟨Subtype.val ⁻¹' S.window a,(S.window a).isOpen.preimage continuous_subtypeVal⟩

theorem covers : iSup S.tr = ⊤ := by
  refine top_unique (fun x _ => ?_)
  obtain ⟨i,hi⟩ := S.property.2 x x.property
  exact (le_iSup S.tr i) hi

def refines : Refinement (X := TopCat.of C) D.trace S.tr :=
  ⟨S.idx,fun a _ h => S.le a h⟩

scoped instance small (a : S.val) : SecondCountableTopology ↥(S.window a) :=
  countable_sub (S.le a) (D.small _)

scoped instance small_pair (a b : S.val) :
    SecondCountableTopology ↥(S.window a ⊓ S.window b : Opens X) :=
  countable_sub inf_le_left (S.small a)

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
