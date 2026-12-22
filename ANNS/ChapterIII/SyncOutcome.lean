module

public import ANNS.ChapterIII.SyncTerminate

/-! # ANNS III.2.71–72. Admissibility and the controlled transform of a monomial sequence -/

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

theorem idle_follow (A : FiniteIdeal R) (m : ℕ) : (idle R).Follow A m A :=
  (FiniteIdeal.pull_id A).symm

theorem idle_ends (x : locus A.ideal m = ∅) : (idle R).Ends A m ∅ :=
  ⟨A,idle_follow A m,x⟩

theorem ends_comp {X₁ : Set N.space} (x : r.Follow A m C) (v : t.Ends C m X₁) :
    (r.comp t).Ends A m X₁ := by
  obtain ⟨P,z,e⟩ := v
  exact ⟨P,x.comp z,e⟩

theorem boundary_next [Finite ι] (h : Boundary F) (hc : I.Nonempty)
    (s : Stage π (Monomial.stratum F I)) : Boundary (after π F (Monomial.stratum F I)) := by
  rw [after_stratum]
  exact h.up hc s

namespace Peel

theorem history (x : Peel m F e w r) (hm : 0 < m) :
    ∀ [Fintype ι] {Γ : Comparisons R} {K : Set R.space} (h : Boundary F),
    Γ.Generated → Γ.Labels F → History Γ h.manifold (selected F Finset.univ) K r := by
  induction x with
  | done => intro _ Γ K h _ _; exact History.idle_route ..
  | @step R T N π τ k ι F e w I t c s p ih =>
    intro _ Γ K h g v
    have hc := c.ok.nonempty hm
    have f : Γ.Fixed (Monomial.stratum F I) := v.stratum I
    refine (History.blow s f (h.respects_stratum hc)).comp ?_
    rw [Route.boundary_blow,← h.selected_after]
    exact ih (boundary_next h hc s) (g.blow h.manifold s f) (v.after_blow g s f)

theorem ends (x : Peel m F e w r) (hm : 0 < m) :
    ∀ [Fintype ι] (h : Boundary F), r.Ends (single h e) m ∅ := by
  induction x with
  | @done R ι F e w d =>
    intro _ h
    exact idle_ends (A := single h e) (Threshold.empty h (Subset.refl _) d)
  | @step R T N π τ k ι F e w I t c s p ih =>
    intro _ h
    have hc := c.ok.nonempty hm
    refine ends_comp (Route.blow_follow s (Threshold.along h hc c.ok.weight)) ?_
    rw [Threshold.transform h hc s c.ok.weight]
    rw [after_stratum] at ih
    exact ih (h.up hc s)

end Peel

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
