module

public import ANNS.ChapterIII.SyncInitialCuts

/-! # ANNS III.2.71–72. Local projections at every initial segment -/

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

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

def finish (n : ℕ) : Vertex R := ⟨_,(path D a n).proj⟩

def past (C : LowerSet ℚ) (n : ℕ) : List (Event R) :=
  (Labels.early C (list D a n)).map Prod.snd

def future (C : LowerSet ℚ) (n : ℕ) : List (Event R) :=
  (Labels.late C (list D a n)).map Prod.snd

def interval (B C : LowerSet ℚ) (n : ℕ) : List (Event R) :=
  (Labels.during B C (list D a n)).map Prod.snd

def vertex (C : LowerSet ℚ) (n : ℕ) : Vertex R :=
  boundaryVertex (finish D a n) (future D a C n)

theorem cut (C : LowerSet ℚ) (n : ℕ) :
    Passage (D n) (singular R) (Vertex.start R) (finish D a n)
      (past D a C n ++ future D a C n) := by
  obtain ⟨r,s⟩ := (a.run (compact D n)).control a.log.modification.target
  rw [past,future,← List.map_append,Labels.partition (ordered D a n),forget]
  exact r.passage s

theorem beginning (C : LowerSet ℚ) (n : ℕ) :
    Passage (D n) (singular R) (Vertex.start R) (vertex D a C n) (past D a C n) :=
  (cut D a C n).split.1

theorem rest (C : LowerSet ℚ) (n : ℕ) :
    Passage (D n) (singular R) (vertex D a C n) (finish D a n) (future D a C n) :=
  (cut D a C n).split.2

theorem between (h : B₀ ≤ C₀) (n : ℕ) :
    Passage (D n) (singular R) (vertex D a B₀ n) (vertex D a C₀ n) (interval D a B₀ C₀ n) := by
  have u := rest D a B₀ n
  have e : interval D a B₀ C₀ n ++ future D a C₀ n = future D a B₀ n := by
    rw [interval,future,future,← List.map_append,Labels.sections (ordered D a n) h]
  rw [← e] at u
  exact u.split.1

theorem top (n : ℕ) : vertex D a ⊤ n = finish D a n := by
  rw [vertex,future,Labels.late_top,List.map_nil,boundaryVertex]

theorem bottom (n : ℕ) : Jump (D n) (Vertex.start R) (vertex D a ⊥ n) := by
  have t := beginning D a ⊥ n
  rw [past,Labels.early_bot,List.map_nil] at t
  cases t with
  | done j => exact j

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
