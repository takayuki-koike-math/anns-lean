module

public import Oka.FibreDimensionComponents

/-! Only finitely many source components matter over a compact neighborhood in the target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem proper_subset (h : IsProperMap (fun x : E => f.base x.val)) (c : IsClosed F)
    (i : F ⊆ E) : IsProperMap (fun x : F => f.base x.val) :=
  h.comp (Topology.IsClosedEmbedding.inclusion i (c.preimage continuous_subtypeVal)).isProperMap

theorem compact_over (h : IsProperMap (fun x : E => f.base x.val))
    (c : IsCompact D) : IsCompact (E ∩ f.base ⁻¹' D) := by
  have e : (Subtype.val '' ((fun x : E => f.base x.val) ⁻¹' D)) = E ∩ f.base ⁻¹' D := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  rw [← e]
  exact (h.isCompact_preimage c).image continuous_subtypeVal

theorem by_components (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (l : ∀ F ∈ components X.A E, Bounded Y.A (jumpOn f F q) n) :
    Bounded Y.A (jumpOn f E q) n := by
  intro y _
  obtain ⟨K,c,r⟩ := exists_compact_mem_nhds y
  let G := {F ∈ components X.A E | (F ∩ (E ∩ f.base ⁻¹' K)).Nonempty}
  have g : G.Finite := AnalyticSets.on_compact X.atlas a (compact_over h c)
  let u := fun F => jumpOn f F q
  have t : ∀ Z ∈ u '' G, IsClosed Z ∧ Bounded Y.A Z n := by
    rintro _ ⟨F,i,rfl⟩
    have e := i.1.1
    exact ⟨(jumpOn_analytic f e.1 (proper_subset h e.1.closed e.2.2) q).closed,l F i.1⟩
  refine (localDim_mono Y.A ?_).trans (finite_bound_union Y.atlas (g.image u) t y)
  filter_upwards [r] with z hz
  rintro ⟨x,hx,rfl⟩
  obtain ⟨F,i,w⟩ := component_through f a hx
  exact ⟨u F,⟨F,⟨i,x,w.1,hx.1,hz⟩,rfl⟩,x,w,rfl⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
