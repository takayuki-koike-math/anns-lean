module

public import ANNS.ChapterIII.OkaGlobalComponents
public import Oka.AnalyticSetsIdentity

/-! # ANNS III.2.45. An identity theorem and nonempty interior of maximal components -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

theorem Irreducible.identity (hi : Irreducible R E) (h : IsComplexSpace R)
    (ha : AnalyticSubset R E) (hb : AnalyticSubset R Z) (hp : p ∈ E)
    (he : ∀ᶠ y in 𝓝 p, y ∈ E → y ∈ Z) : E ⊆ Z := by
  let := (complex h).hausdorff
  let := (complex h).countable
  let := remark_2_30 (complex h)
  obtain ⟨x,rfl⟩ := (topology R).surjective p
  exact (incl_iff E Z).mp (Oka.Grauert.AnalyticSets.Irreducible.identity (atlas h) (analytic h ha)
    ((irreducible_preimage h).mpr hi) (analytic h hb) (p := x) hp
    ((topology R).continuous.continuousAt.eventually he))

theorem Irreducible.dense (hi : Irreducible R E) (h : IsComplexSpace R)
    (ha : AnalyticSubset R E) (hb : AnalyticSubset R Z) (hn : ¬ E ⊆ Z) :
    closure (E \ Z) = E := by
  apply Subset.antisymm (closure_minimal sdiff_subset (analytic_closed ha))
  intro x hx
  apply mem_closure_iff_frequently.mpr
  intro h'
  exact hn (hi.identity h ha hb hx (h'.mono fun y hy he ↦ by_contra fun hn' ↦ hy ⟨he,hn'⟩))

theorem component_interior (h : IsComplexSpace R) (hz : Z ∈ components R univ) :
    (interior Z).Nonempty := by
  obtain ⟨x,_,hx⟩ := uncovered h (all_analytic R) hz
  refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [(locally_finite h (all_analytic R)).iInter_compl_mem_nhds
    (fun A ↦ analytic_closed A.property.1.1) x] with y hy
  obtain ⟨A,ha,hey⟩ := mem_sUnion.mp ((cover h (all_analytic R)).ge (mem_univ y))
  have hax : x ∈ A := by_contra fun hn ↦ (mem_iInter₂.mp hy ⟨A,ha⟩ hn) hey
  exact hx A ha hax ▸ hey

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
