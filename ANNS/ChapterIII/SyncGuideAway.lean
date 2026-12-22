module

public import ANNS.ChapterIII.SyncGuide

/-! # ANNS III.2.71–72. A controlled transform over points outside the original support -/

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
open Samuel MinimalAmbient ANNS.ChapterIII.ComplexTangent
open LocalCoordinates SurfaceDescent SurfaceDescent.Curve
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
    {H₀ : ℕ → ℕ} {c₀ k₀ : ℕ} {x : R.space} {y : T.space}
    {M₁ : FiniteIdeal S} {N₁ : FiniteIdeal T}
variable {b : Band A m H₀ k₀} {c : Band B m H₀ k₀}
    {ε : LocalRing T y} {E₁ F₁ : FiniteIdeal T}

theorem unit_from_control (h : IsComplexManifold R) (w : r.Follow A n C)
    (t : A.atPoint (π.val.base y) = ⊤) (hn : 0 < n)
    (e : (r.exceptionalProduct h).atPoint y = Ideal.span {ε}) :
    IsUnit ε := by
  have q := controlled_at h w y e
  rw [t,Ideal.map_top,← Ideal.span_singleton_pow] at q
  exact Ideal.span_singleton_eq_top.mp
    (top_unique (q.le.trans (Ideal.mul_le_left.trans (Ideal.pow_le_self (ne_of_gt hn)))))

theorem off_from_control (h : IsComplexManifold R) (w : r.Follow A n C)
    (t : A.atPoint (π.val.base y) = ⊤) (hn : 0 < n)
    (e : (r.exceptionalProduct h).atPoint y = Ideal.span {ε}) :
    y ∉ locus C.ideal n := by
  rw [controlled_locus h w e,t,Ideal.map_top]
  intro l
  exact (IsLocalRing.maximalIdeal.isMaximal (LocalRing T y)).ne_top
    (top_unique (l.trans ((Ideal.pow_le_self (ne_of_gt hn)).trans Ideal.mul_le_right)))

namespace Band

theorem away (g : r.Follow b.guide (markOf m H₀ k₀) N₁)
    (d : PresentationOfSize C m)
    (s₀ : StrictData (A.pull π) C (r.exceptionalProduct b.space.manifold))
    (u : ranks A (π.val.base y) ≠ H₀) :
    y ∉ locus N₁.ideal (markOf m H₀ k₀) ∧ ranks C y = ranks A (π.val.base y) := by
  have h : b.guide.atPoint (π.val.base y) = ⊤ :=
    not_ne_iff.mp fun v => u (b.supported (b.guide.ideal.mem_support.mpr v))
  let _ := ((corollary_2_5 b.space.manifold).2 (π.val.base y)).1
  let _ := ((corollary_2_5 d.manifold).2 y).1
  obtain ⟨W⟩ := axes_at (d.pure y)
  obtain ⟨ε,e,z⟩ := passage_at b.space.manifold s₀ y
  exact ⟨off_from_control b.space.manifold g h b.mark_pos e,
    z.ranks_away W (unit_from_control b.space.manifold g h b.mark_pos e)⟩

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
