module

public import ANNS.ChapterIII.SyncActiveSegment

/-! # ANNS III.2.71–72. Induction on the finite set of active labels in an interval -/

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
variable {A₀ B₀ C₀ : LowerSet ℚ} {U₀ : Opens R.space} {t₀ : ℚ}
variable {s₀ : OrderedBlowups π Z}
variable {p₀ : N ⟶ J} {l₀ : List ℚ} {f₀ : Finset ℚ}

namespace OrderedBlowups

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem segment (s : OrderedBlowups π Z) (b : B₀ ≤ C₀) (F : Finset ℚ)
    (m : ∀ t, t ∈ F ↔ t ∉ B₀ ∧ t ∈ C₀ ∧ t ∈ s.active (range i.val.base)) :
    s.Segment i B₀ C₀ (F.sort (· ≤ ·)) := by
  induction F using Finset.induction_on_min generalizing B₀ with
  | empty =>
    rw [Finset.sort_empty]
    exact s.empty_segment b (fun t f g h => Finset.notMem_empty t ((m t).mpr ⟨f,g,h⟩))
  | insert t F h ih =>
    have ht : t ∉ F := fun e => lt_irrefl _ (h t e)
    rw [Finset.sort_insert (· ≤ ·) (fun y e => (h y e).le) ht]
    obtain ⟨bt,ct,a⟩ := (m t).mp (Finset.mem_insert_self _ _)
    have l : B₀ ≤ LowerSet.Iio t :=
      fun y e => show y < t from lt_of_not_ge fun v => bt (B₀.lower v e)
    have g : LowerSet.Iic t ≤ C₀ := fun y e => C₀.lower (show y ≤ t from e) ct
    apply s.cons_segment l _ a
    · apply ih g
      intro y
      constructor
      · intro u
        have k := (m y).mp (Finset.mem_insert_of_mem u)
        exact ⟨not_le.mpr (h y u),k.2⟩
      · rintro ⟨e,c,w⟩
        have v : y ∉ B₀ := fun f => e (le_of_lt (show y < t from l f))
        rcases Finset.mem_insert.mp ((m y).mpr ⟨v,c,w⟩) with rfl | o
        · exact (e (le_refl y)).elim
        · exact o
    intro y f u v
    have k : y < t := u
    rcases Finset.mem_insert.mp ((m y).mpr ⟨f,C₀.lower k.le ct,v⟩) with rfl | o
    · exact lt_irrefl _ k
    · exact (h _ o).asymm k

theorem entire (s : OrderedBlowups π Z) (F : Finset ℚ)
    (e : ∀ t, t ∈ F ↔ t ∈ s.active (range i.val.base)) :
    ∃ (J : LocRingSpC) (q : J ⟶ G), Nonempty (Square i q π) ∧
      s.ChainAt i (𝟙 G) q (F.sort (· ≤ ·)) := by
  have v := s.segment (i := i) (bot_le (a := (⊤ : LowerSet ℚ))) F
    (fun t => by simp only [LowerSet.notMem_bot,LowerSet.mem_top,not_false_eq_true,true_and,e])
  unfold Segment at v
  rw [s.first,s.last] at v
  obtain ⟨J,q,m,l⟩ := v G (𝟙 _) (SharedOpen.unchanged i)
  rw [Category.comp_id] at m
  exact ⟨J,q,m,l⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
