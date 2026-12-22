module

public import ANNS.ChapterIII.LocalBlowUniversal

/-! # ANNS III.2.71–72. Every factor between two modifications is itself a modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}
variable {τ : N ⟶ R} {p q : T ⟶ G} {s : Stabilizing W}

theorem proper_factor (a : Over π W) (b : Over τ W) (e : ψ ≫ π = τ) :
    IsProperMap ψ.val.base := by
  let _ : T2Space G.space.toPresheafedSpace := a.source.hausdorff
  apply isProperMap_of_comp_of_t2 ψ.val.base.hom.continuous π.val.base.hom.continuous
  change IsProperMap (ψ ≫ π).val.base
  rw [e]
  exact b.proper

theorem onto_factor (a : Over π W) (b : Over τ W) (e : ψ ≫ π = τ) :
    Function.Surjective ψ.val.base := by
  have p := proper_factor a b e
  have v : π.val.base ⁻¹' Wᶜ ⊆ range ψ.val.base := by
    intro x hx
    obtain ⟨y,hy⟩ := b.onto (π.val.base x)
    exact ⟨y,Marked.away_injective a hx ((map_comp _ _ e y).trans hy)⟩
  exact fun x => closure_minimal v p.isClosed_range (a.dense x)

theorem away_factor (a : Over π W) (b : Over τ W) (e : ψ ≫ π = τ) :
    Away ψ (π.val.base ⁻¹' W) := by
  obtain ⟨T,j,hj,v,t⟩ := b.away
  obtain ⟨S,k,hk,w,u⟩ := a.away
  have g : range (j ≫ τ).val.base ⊆ range (k ≫ π).val.base := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := a.onto (τ.val.base (j.val.base x))
    obtain ⟨y,hy⟩ := w.ge (show z ∈ π.val.base ⁻¹' Wᶜ by
      rw [mem_preimage,hz]
      exact v.le ⟨x,rfl⟩)
    exact ⟨y,(congrArg π.val.base hy).trans hz⟩
  obtain ⟨f,hf,l⟩ := sub_open (j ≫ τ) (k ≫ π) g
  have q : j ≫ ψ = f ≫ k := by
    apply unique_over (i := j ≫ τ) a (space_out j b.source) (ReducedFunctions.reduced_open j b.sourceReduced)
    · exact b.dense.preimage (embedding j).isOpenMap
    · rw [Category.assoc,e]
    rw [Category.assoc,l]
  refine ⟨T,j,hj,?_,?_⟩
  · rw [v,← e]
    rfl
  rw [q]
  exact comp_open _ _

theorem over_factor (a : Over π W) (b : Over τ W) (e : ψ ≫ π = τ) :
    Over ψ (π.val.base ⁻¹' W) := by
  refine ⟨b.source,a.source,b.sourceReduced,a.sourceReduced,proper_factor a b e,
    onto_factor a b e,analytic_preimage a.analytic π,?_,away_factor a b e⟩
  change Dense ((ψ ≫ π).val.base ⁻¹' Wᶜ)
  rw [e]
  exact b.dense

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
