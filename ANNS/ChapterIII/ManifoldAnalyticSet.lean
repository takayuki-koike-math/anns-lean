module

public import ANNS.ChapterIII.OkaManifoldAtlas
public import ANNS.ChapterIII.ManifoldCoherence
public import ANNS.ChapterIII.ThreeLemma
public import Oka.AtlasIdeal

/-! # ANNS III.2.8(i). The full ideal of a locally analytic set in an arbitrary complex manifold -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Oka

variable {U V W : Opens X} {S : Set X}

open Coherence

abbrev AnalyticSubset (A : Atlas X) (S : Set X) := Stein.AnalyticSubset A.oka S

abbrev ideal (A : Atlas X) (S : Set X) :
    (SheafOfModules.unit A.scalarSheaf).Submodule := A.oka.ideal S

abbrev vanish (A : Atlas X) (S : Set X) : SheafOfModules.{0} A.scalarSheaf :=
  A.oka.vanishingIdeal S

theorem mem_ideal (t : A.Ring U) :
    t ∈ (A.ideal S).obj (op U) ↔ ∀ x : U, x.val ∈ S → t.val x = 0 := Iff.rfl

theorem analytic_iff :
    A.AnalyticSubset S ↔ IsClosed S ∧ LocallyFinitelyGenerated (A.vanish S) := by
  rw [show A.AnalyticSubset S ↔ _ from A.oka_atlas.analytic_iff (E := S)]
  exact and_congr_right' ⟨local_of_isFiniteType,isFiniteType_of_local⟩

/-- The subobject step of III.1.43 applied to the structure sheaf of III.2.5. -/
theorem coherent_ideal (hs : A.AnalyticSubset S) : Coherent (A.vanish S) :=
  A.coherent.sub (A.ideal S).ι (local_of_isFiniteType (A.oka_atlas.ideal_finite hs))

theorem coherent_quotient (hs : A.AnalyticSubset S) : Coherent (cokernel (A.ideal S).ι) :=
  A.coherent.cokernel (A.ideal S).ι (coherent_ideal hs).1

theorem analytic_iff_coherent :
    A.AnalyticSubset S ↔ IsClosed S ∧ Coherent (A.vanish S) :=
  ⟨fun hs ↦ ⟨hs.closed,coherent_ideal hs⟩,fun h ↦ analytic_iff.mpr ⟨h.1,h.2.1⟩⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
