module

public import ANNS.ChapterIII.ReducedFunctionSheaf
public import ANNS.ChapterIII.AnalyticDomainGerm
public import ANNS.ChapterIII.SpaceZeroSets

/-! # ANNS III.2.45. A quotient chart of a reduced complex space is an Oka presentation -/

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

namespace ReducedFunctions

open Oka Oka.Stein

variable (K : DefiningIdeal (model D)) (h : IsComplexSpace K.object) (hr : Reduced K.object)

theorem range_coordinates : Set.range (coordinates K) = Euclidean.ambient K.support := by
  ext z
  exact ⟨fun ⟨p,e⟩ ↦ ⟨p.val,p.property,e⟩,fun ⟨p,hp,e⟩ ↦ ⟨⟨p,hp⟩,e⟩⟩

theorem pull_analytic (W : Opens K.object.space) (g : H n → ℂ)
    (hg : ∀ p ∈ W, AnalyticAt ℂ g (coordinates K p)) :
    ∃ t : Sections K.object.space W, ∀ p : W, K.object.value p t = g (coordinates K p.val) := by
  have ho : IsOpen {z : D | AnalyticAt ℂ g z.val} :=
    isOpen_iff_mem_nhds.mpr fun z hz ↦ (Euclidean.eventually_ambient z).mp
      (AnalyticAt.eventually_analyticAt hz)
  let V : Opens D := ⟨_,ho⟩
  let s := (Atlas.domain D).ofGood V (fun z ↦ g z.val)
    (fun _ h' ↦ (Atlas.domain_iff (u := g) fun _ ↦ rfl).mpr h')
  have i : W ≤ K.pre V := fun _ hp ↦ hg _ hp
  refine ⟨K.object.space.presheaf.map (homOfLE i).op (K.restriction V s),fun p ↦ ?_⟩
  rw [AnalyticGeometry.value_res i,K.value_restrict]
  exact Atlas.value (A := Atlas.domain D) s _

theorem presentation (hK : K.IsCoherent) :
    Oka.Stein.Presentation (functions h hr) (coordinates K) where
  embedding := coordinate_embedding K
  analytic p := by
    rw [range_coordinates]
    exact (Euclidean.analytic_iff p.val K.support).mp
      (Branches.analytic_germ (analytic_support K hK.1) p.val)
  pull := pull_analytic K
  localRep := represents K

end ReducedFunctions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
