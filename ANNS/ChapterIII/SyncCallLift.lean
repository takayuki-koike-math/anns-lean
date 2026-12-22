module

public import ANNS.ChapterIII.SyncSectionTransfer

/-! # ANNS III.2.71–72. Starting from an actual solution of the restricted coefficient problem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}

theorem covered_onSlice (M : FiniteIdeal R) [Fintype ι] (v : Listing w) :
    covered (onSlice M (w.map ℱ)) = M.ideal.inclusionMap.val.base ⁻¹' selected ℱ Finset.univ := by
  rw [onSlice_map,v.covered_eq,selected_inverse]

theorem SliceCall.of_solution [Fintype ι] (c : CoefficientTransform A n M C)
    (u : Boundary (augmented M.ideal.support ℱ)) (v : Listing w)
    (e : Γ.Generated) (m : Γ.Keeps M) (j : Γ.Keeps C) (l : Γ.Labels ℱ)
    (g : P₁.Solves (Comparisons.matching (C.pull M.ideal.inclusionMap)
      (inverse M.ideal.inclusionMap ℱ)) (c.equation.manifold c.manifold)
      (onSlice M (w.map ℱ)) (C.pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      SliceCall P₁ M C (w.map ℱ) (factorial (n+1)) r ∧ r.Ends A (n+1) ∅ ∧
        History Γ c.manifold (M.ideal.support ∪ covered (w.map ℱ)) K r := by
  obtain ⟨U,φ,d,t,x,y⟩ := g
  rw [covered_onSlice M v] at y
  let i := M.ideal.inclusionMap
  let p : Problem R := ⟨Γ,c.manifold,M.ideal.support ∪ selected ℱ Finset.univ,K,A⟩
  let B := C.pull i
  let q : Problem M.ideal.object :=
    ⟨Comparisons.matching B (inverse i ℱ),c.equation.manifold c.manifold,
      i.val.base ⁻¹' selected ℱ Finset.univ,i.val.base ⁻¹' K,B⟩
  have f : SliceData.SectionOf n (SliceData.start M) p q :=
    ⟨⟨C,c,(FiniteIdeal.pull_id B).symm⟩,⟨ι,inferInstance,ℱ,u,rfl,Subset.rfl⟩,
      Subset.rfl,e,m,Marked.Linked.initial m j l⟩
  obtain ⟨T,π,k,r,x₁,s,z,b⟩ := f.resolve (t := t)
    (Labelled.on_hypersurface u c.equation) y x.ends
  rw [v.covered_eq]
  exact ⟨T,π,k,r,⟨U,φ,d,t,x₁,x,s⟩,z,b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
