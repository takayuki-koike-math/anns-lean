module

public import ANNS.ChapterIII.SyncCutCharts

/-! # ANNS III.2.71–72. Global intermediate projections including the prescribed endpoints -/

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

namespace AtCut

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem start : AtCut D a ⊥ (Vertex.start R) := by
  have h := a.log.modification.target
  have hr := a.log.modification.targetReduced
  have s := Steps.identity h hr (singular R)
  have t := s.over (SingularLocus.analytic h) (dense_outside h hr)
  exact ⟨⟨t,of_steps t s⟩,fun n => Windows.initial_projection D a (n := n) Subset.rfl⟩

theorem finish : AtCut D a ⊤ ⟨T,π⟩ :=
  ⟨a.log.resolve.toModificationByCenters,
    fun n => Windows.last_projection D a (n := n) Subset.rfl⟩

/-- Choose each global space only once, with the given source, target
and global map at the two ends. -/
def level (C : LowerSet ℚ) : Vertex R :=
  if C = ⊥ then Vertex.start R else
  if C = ⊤ then ⟨T,π⟩ else (build D a C).choose

theorem first : level D a ⊥ = Vertex.start R := by simp [level]

theorem last : level D a ⊤ = ⟨T,π⟩ := by
  have h : (⊤ : LowerSet ℚ) ≠ ⊥ := by
    intro e
    have u : (0 : ℚ) ∈ (⊤ : LowerSet ℚ) := LowerSet.mem_top
    rw [e] at u
    exact LowerSet.notMem_bot u
  simp [level,h]

theorem valid (C : LowerSet ℚ) : AtCut D a C (level D a C) := by
  by_cases h : C = ⊥
  · rw [h,first]; exact start D a
  by_cases g : C = ⊤
  · rw [g,last]; exact finish D a
  simp only [level,h,g,ite_false]
  exact (build D a C).choose_spec

theorem finite (x : AtCut D a C₀ u) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (Windows.incl D n).val.base) :
    ∃ (J : LocRingSpC) (q : J ⟶ G), Nonempty (Square i q u.proj) ∧
      Nonempty (Square i q (Windows.vertex D a C₀ n).proj) ∧
      Steps q (singular G) (Windows.past D a C₀ n).length := by
  obtain ⟨k,r,y,z,e⟩ := (Windows.beginning D a C₀ n).initial
  have t := x.centers.modification
  obtain ⟨J,q,⟨s⟩,g⟩ := z.steps y t.target t.targetReduced (h.trans (Windows.small D n))
  rw [SingularLocus.preimage_open] at g
  rw [← e,events_length]
  exact ⟨J,q,(x.restrict h).symm.exchange s,⟨s⟩,g⟩

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
