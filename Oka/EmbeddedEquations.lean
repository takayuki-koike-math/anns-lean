module

public import Oka.AnalyticAnnihilator
public import Oka.EmbeddedStein

/-! Intrinsic and ambient equations for relative analytic subsets of embedded spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {i : X → V} {E : Set X}



/-- Analyticity relative to a locally analytic subset need only be tested at
points of the ambient subset. The subset need not be closed in the vector space. -/
theorem analytic_iff_ambient (a : Presentation A i) :
    AnalyticSubset A E ↔ ∀ p, Second.AnalyticSetAt (i '' E) (i p) := by
  constructor
  · intro h p
    obtain ⟨U,hp,n,g,hg⟩ := h p
    choose u hu he using fun j => a.localRep p U hp (g j)
    have hl := (show ∀ᶠ x in 𝓝 p, x ∈ U from U.isOpen.mem_nhds hp).and
      (eventually_all.mpr he)
    rw [a.embedding.toIsInducing.nhds_eq_comap,eventually_comap] at hl
    obtain ⟨m,v,hv,hw⟩ := (a.analytic p).cuts u hu
    refine ⟨m,v,hv,?_⟩
    filter_upwards [hl,hw] with z hz hz'
    rw [← hz']
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hU,heq⟩ := hz x rfl
      exact ⟨⟨x,rfl⟩,fun j => (heq j hU).symm.trans ((hg ⟨x,hU⟩).mp hx j)⟩
    · rintro ⟨⟨x,rfl⟩,h0⟩
      obtain ⟨hU,heq⟩ := hz x rfl
      exact ⟨x,(hg ⟨x,hU⟩).mpr (fun j => (heq j hU).trans (h0 j)),rfl⟩
  · intro h p
    obtain ⟨n,g,hg,he⟩ := h p
    obtain ⟨D,hD,ho,hp⟩ := mem_nhds_iff.mp ((a.embedding.continuous.tendsto p).eventually
      (he.and (eventually_all.mpr fun j => (hg j).eventually_analyticAt)))
    let U : Opens X := ⟨D,ho⟩
    choose u hu using fun j => a.pull U (g j) (fun _ hx => (hD hx).2 j)
    refine ⟨U,hp,n,u,fun x => ?_⟩
    simp only [hu]
    rw [← (hD x.property).1]
    exact (a.embedding.injective.mem_set_image).symm

end Oka.Grauert
