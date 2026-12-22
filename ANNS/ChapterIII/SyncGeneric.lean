module

public import ANNS.ChapterIII.SyncPeeling
public import ANNS.ChapterIII.MarkedMultiplicityInvariant

/-! # ANNS III.2.71–72. Generic orders on branches of two boundary presentations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
open Threshold
variable {w : List ι} {z : List σ} {I J : Finset ι} {I₁ J₁ : Finset σ}
    {e : ι → ℕ} {b : σ → ℕ} {μ : Faces ι} {ν : Faces σ}
    {p N₀ : ℕ} {B₀ : σ → Set S.space}
variable {i₀ : ι} {j₀ : σ} {d₁ d₂ : ℕ}

theorem Rows.union [Fintype ι] [Fintype σ] (v : Rows a (w.map F) (z.map B₀))
    (d : Listing w) (c : Listing z) :
    a.Fixed (selected F Finset.univ) (selected B₀ Finset.univ) := by
  rw [← d.covered_eq F,← c.covered_eq B₀]
  exact v.covered_eq

theorem Pairs.Fixed.one_branch [Fintype ι] [Fintype σ]
    (f : a.Fixed (selected F Finset.univ) (selected B₀ Finset.univ))
    (t : a.Fixed (F i₀) (B₀ j₀)) (h : Boundary F) (g : Boundary B₀) :
    a.Fixed {x | through F x = {i₀}} {y | through B₀ y = {j₀}} := by
  intro G i j _ _ q
  have e : selected (inverse i F) Finset.univ = selected (inverse j B₀) Finset.univ := by
    rw [selected_inverse,selected_inverse,f q]
  ext x
  change through (inverse i F) x = {i₀} ↔ through (inverse j B₀) x = {j₀}
  have w : x ∈ inverse i F i₀ ↔ x ∈ inverse j B₀ j₀ := Set.ext_iff.mp (t q) x
  exact ⟨fun u => single_branch_transfer (h.restrict i) (g.restrict j) e u
      (w.mp (u.ge (mem_singleton _))),
    fun u => single_branch_transfer (g.restrict j) (h.restrict i) e.symm u
      (w.mpr (u.ge (mem_singleton _)))⟩

/-- The pieces of a branch with any prescribed generic order agree
even when the two original monomial presentations are unrelated. -/
theorem Pairs.Fixed.layer [Fintype ι] [Fintype σ]
    (f : a.Fixed (selected F Finset.univ) (selected B₀ Finset.univ))
    (t : a.Fixed (F i₀) (B₀ j₀)) (h : Boundary F) (g : Boundary B₀)
    (k : a.Keeps A B) (n : ℕ) :
    a.Fixed (closure (stratumOrder F A i₀ n)) (closure (stratumOrder B₀ B j₀ n)) := by
  intro G i j hi hj q
  have u : IsOpenMap i.val.base := hi.base_open.isOpenMap
  have v : IsOpenMap j.val.base := hj.base_open.isOpenMap
  rw [u.preimage_closure_eq_closure_preimage i.val.base.hom.continuous,
    v.preimage_closure_eq_closure_preimage j.val.base.hom.continuous,
    stratumOrder,stratumOrder,preimage_inter,preimage_inter,preimage_sdiff,preimage_sdiff,
    f.one_branch t h g q,k.order n q,k.order (n+1) q]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
