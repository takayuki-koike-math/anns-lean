module

public import ANNS.ChapterIII.SyncCutComparison

/-! # ANNS III.2.71–72. Directed open charts for any specified cut -/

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
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem piece (C : LowerSet ℚ) (n : ℕ) :
    ∃ P : LocalBlowups.Chart (singular R),
      range P.incl.val.base = range (incl D n).val.base ∧
      Nonempty (Square P.incl P.proj (vertex D a C n).proj) ∧
      Factored P.proj (P.incl.val.base ⁻¹' singular R) := by
  have g := a.log.modification
  obtain ⟨k,r,x,y,_⟩ := (beginning D a C n).initial
  obtain ⟨P,e,t,l⟩ := y.piece x g.target g.targetReduced (SingularLocus.analytic g.target)
    (dense_outside g.target g.targetReduced)
  exact ⟨P,e.trans (image D n).symm,t,of_steps P.proper l⟩

theorem charts (C : LowerSet ℚ) :
    ∃ M : ℕ → LocalBlowups.Chart (singular R),
      Compatible M ∧ Covers M ∧
      (∀ n, range (M n).incl.val.base = range (incl D n).val.base) ∧
      (∀ n, Nonempty (Square (M n).incl (M n).proj (vertex D a C n).proj)) ∧
      ∀ n, Factored (M n).proj ((M n).incl.val.base ⁻¹' singular R) := by
  choose M e s t using piece D a C
  have p (n m : ℕ) (l : n ≤ m) : (M n).Included (M m) := by
    have u := (e n).le.trans (mono D l)
    have c := compare_vertex D a C (e n).le u
    exact from_shared (s n).some (s m).some (u.trans (e m).ge) c.some
  refine ⟨M,fun i j => ⟨max i j,p _ _ (le_max_left _ _),p _ _ (le_max_right _ _)⟩,
    ?_,e,s,t⟩
  intro x
  obtain ⟨n,h⟩ := point D x
  exact ⟨n,(e n).ge h⟩

end Windows

/-- A *single* global intermediate projection at the cut, presented by
all the finite histories on their entire retained open sets. -/
structure AtCut (D : CompactExhaustion R.space) (a : ResolutionAtlas π)
    (C : LowerSet ℚ) (x : Vertex R) : Prop where
  centers : ModificationByCenters x.proj (singular R)
  full : ∀ n, Coincide (Windows.incl D n) x.proj (Windows.vertex D a C n).proj

namespace AtCut

theorem restrict (x : AtCut D₀ atlas C₀ u) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (Windows.incl D₀ n).val.base) :
    Coincide i u.proj (Windows.vertex D₀ atlas C₀ n).proj :=
  (x.full n).restrict h

theorem build (D : CompactExhaustion R.space) (a : ResolutionAtlas π) (C : LowerSet ℚ) :
    ∃ x, AtCut D a C x := by
  have g := a.log.modification
  obtain ⟨M,c,o,e,s,t⟩ := Windows.charts D a C
  obtain ⟨G,p,b,m⟩ := c.centers g.target g.targetReduced o (SingularLocus.analytic g.target)
    (singular_smooth_off R) t
  exact ⟨⟨G,p⟩,b,fun n => (Coincide.of_pair (m n).some (s n).some).restrict (e n).ge⟩

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
