module

public import ANNS.ChapterIII.SerreGlobalDuality

/-! # ANNS III.2.121. Closed representatives on every rank locus -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

variable {M : Coefficients A} (h : Modules.FiniteLocallyFree M)
variable (b : A.Pure n) [T2Space X] [CompactSpace X]

local instance loc_compact (i : ranks h) : CompactSpace (locus h i) := compact_locus h i

abbrev onRank (i : ranks h) : Object (A.openAtlas (locus h i)) i.val :=
  Gluing.ofModule (restricted_rank h i)

abbrev onRankIso (i : ranks h) : restrict h i ≅ (onRank h i).sheaf :=
  Gluing.sectionIso (restricted_rank h i)

abbrev leftCycles (q : ℕ) (i : ranks h) :=
  cycles ((onRank h i).data.dbar ⊤ 0) q

abbrev rightCycles (n l : ℕ) (i : ranks h) :=
  cycles ((Dual.bundle (onRank h i).data).data.dbar ⊤ n) l

def leftClass (q : ℕ) (i : ranks h) (u : leftCycles h q i) : localGroup h q i :=
  ordinary (Atlas.open_pure b (locus h i)) (E := onRank h i) (onRankIso h i) q
    (classOf _ (fun _ z ↦ (onRank h i).data.dbar_square z) q u)

def rightClass (l : ℕ) (i : ranks h) (w : rightCycles h n l i) : localTwisted h b l i :=
  twisted (Atlas.open_pure b (locus h i)) (E := onRank h i) (onRankIso h i) l
    (classOf _ (fun _ z ↦ (Dual.bundle (onRank h i).data).data.dbar_square z) l w)

theorem left_onto (q : ℕ) (i : ranks h) : Function.Surjective (leftClass h b q i) := by
  intro x
  obtain ⟨v,rfl⟩ := (ordinary (Atlas.open_pure b (locus h i)) (E := onRank h i)
    (onRankIso h i) q).surjective x
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨u,rfl⟩

theorem right_onto (l : ℕ) (i : ranks h) : Function.Surjective (rightClass h b l i) := by
  intro x
  obtain ⟨v,rfl⟩ := (twisted (Atlas.open_pure b (locus h i)) (E := onRank h i)
    (onRankIso h i) l).surjective x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨w,rfl⟩

end Serre

end ANNS.ChapterIII.ComplexGeometry
