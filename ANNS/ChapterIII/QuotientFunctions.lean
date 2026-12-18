module

public import ANNS.ChapterIII.DomainFunctions
public import ANNS.ChapterIII.QuotientPatch
public import ANNS.ChapterIII.ClosedLocalLifts

/-! # ANNS III.2.45. Ambient representatives of local functions on a quotient chart -/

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

def coordinates (K : DefiningIdeal (model D)) (p : K.base) : H n := p.val.val

theorem represents (K : DefiningIdeal (model D)) (p : K.base)
    (W : Opens K.object.space) (hp : p ∈ W) (s : Sections K.object.space W) :
    ∃ g : H n → ℂ, AnalyticAt ℂ g (coordinates K p) ∧
    ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ W, K.object.value ⟨y,hy⟩ s = g (coordinates K y) := by
  obtain ⟨U,rfl⟩ := K.pre_surjective W
  obtain ⟨V,i,hv,t,ht⟩ := K.section_lift (x := p.val) s hp
  let j : K.pre V ≤ K.pre U := fun _ hy ↦ i hy
  have he : K.object.space.presheaf.map (homOfLE j).op s = K.restriction V t :=
    Subtype.ext (funext fun z ↦ (ht z).symm)
  refine ⟨Euclidean.extend V t,Euclidean.analytic hv t,?_⟩
  filter_upwards [(K.pre V).isOpen.mem_nhds (show p ∈ K.pre V from hv)] with y hy _
  exact (value_res (R := K.object) j s ⟨y,hy⟩).symm.trans
    ((congrArg (K.object.value (U := K.pre V) ⟨y,hy⟩) he).trans
      ((K.value_restrict ⟨y,hy⟩ t).trans (Euclidean.value hy t).symm))

theorem coordinate_embedding (K : DefiningIdeal (model D)) :
    Topology.IsEmbedding (coordinates K) :=
  Topology.IsEmbedding.subtypeVal.comp K.inclusion_closed.isEmbedding

end ReducedFunctions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
