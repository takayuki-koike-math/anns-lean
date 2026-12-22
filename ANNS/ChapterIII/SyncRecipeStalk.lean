module

public import ANNS.ChapterIII.SyncRecipeBuild

/-! # ANNS III.2.71–72. Full rank conditions in the radical of the chosen marker -/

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

def jetMark (h : IsComplexManifold R) (A : FiniteIdeal R) (m : ℕ)
    (H₀ : ℕ → ℕ) (k₀ : ℕ) : FiniteIdeal R :=
  (recipe m H₀ k₀).value A (testSheaf h A)

theorem jetMark_marker (h : IsComplexManifold R) (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ)
    (e : Γ.Keeps A) (u : Dense A.ideal.supportᶜ) :
    Marker h Γ A H₀ k₀ (rowCount m k₀) (jetMark h A m H₀ k₀)
      (recipe m H₀ k₀).degree :=
  (recipe m H₀ k₀).builds h e u fun _ => minorSheaf_kept h e _ _ _

theorem paired_jetMark (h : IsComplexManifold R) (h₁ : IsComplexManifold S)
    (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ) (e : a.Keeps A B) :
    a.Keeps (jetMark h A m H₀ k₀) (jetMark h₁ B m H₀ k₀) :=
  (recipe m H₀ k₀).matchesPair e (paired_test h h₁ e)

theorem jetMark_bound (h : IsComplexManifold R) (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ)
    (A : FiniteIdeal R) (x : R.space) [IsNoetherianRing (LocalRing R x)] :
    TestBound (constants R x) (A.atPoint x) H₀ k₀ (rowCount m k₀)
      ((jetMark h A m H₀ k₀).atPoint x).radical := by
  intro i
  rw [← minorSheaf_at h]
  exact (recipe m H₀ k₀).contains A (testSheaf h A) x i (Finset.mem_univ _)

theorem jetMark_all (p : PresentationOfSize A m) (w : Window (Fin m) H₀ k₀)
    (e : ranks A x = H₀) (i : ℕ) :
    (minorSheaf p.manifold A i (H₀ i+1) ((H₀ i+1)*i)).atPoint x ≤
      (radical (jetMark p.manifold A m H₀ k₀).ideal).atPoint x := by
  subst H₀
  let _ := ((corollary_2_5 p.manifold).2 x).1
  obtain ⟨b⟩ := axes_at (p.pure x)
  rw [radical_stalk,minorSheaf_at]
  exact (jetMark_bound p.manifold m (ranks A x) k₀ A x).all_ranks
    le_rfl b MonomialOrder.lex w _ _ _ (Nat.lt_succ_self _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
