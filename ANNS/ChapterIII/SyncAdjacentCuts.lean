module

public import ANNS.ChapterIII.SyncPresentedCenter

/-! # ANNS III.2.71–72. The two cuts on the sides of a single label -/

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
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}
variable {p : N ⟶ P} {j₀ : P ⟶ R} {A₂ B₂ : Set T.space}
variable {t₀ : ℚ} {X₀ : AtCut D₀ atlas (LowerSet.Iio t₀) u} {Y₀ : AtCut D₀ atlas (LowerSet.Iic t₀) v}

namespace Labels

theorem adjacent (t : ℚ) : LowerSet.Iio t ≤ LowerSet.Iic t :=
  fun s h => show s ≤ t from le_of_lt h

theorem only {t s : ℚ} (h : s ∉ LowerSet.Iio t) (g : s ∈ LowerSet.Iic t) : s = t :=
  le_antisymm g (le_of_not_gt h)

variable {α : Type*} {l : List (ℚ × α)} {a : α}

theorem during_adjacent {s : ℚ} :
    (s,a) ∈ during (LowerSet.Iio t₀) (LowerSet.Iic t₀) l ↔
    (s,a) ∈ l ∧ s = t₀ := by
  rw [during_mem]
  exact and_congr_right fun _ =>
    ⟨fun h => only h.1 h.2,by rintro rfl; exact ⟨lt_irrefl s,le_refl s⟩⟩

theorem sole (e : Ordered l) (h : (t₀,a) ∈ l) (f : ∀ p ∈ l, p.1 = t₀) :
    l = [(t₀,a)] := by
  cases l with
  | nil => cases h
  | cons b l =>
    have k := f b (by simp)
    have u : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      have g : b.1 < y.1 := (List.pairwise_cons.mp e).1 y hy
      rw [k,f y (List.mem_cons_of_mem _ hy)] at g
      exact lt_irrefl _ g
    subst l
    rw [List.mem_singleton] at h
    rw [h]

theorem single (e : Ordered l) (h : (t₀,a) ∈ l) :
    during (LowerSet.Iio t₀) (LowerSet.Iic t₀) l = [(t₀,a)] := by
  refine sole (List.Pairwise.filter _ (List.Pairwise.filter _ e))
    (during_adjacent.mpr ⟨h,rfl⟩) ?_
  rintro ⟨s,b⟩ hb
  exact (during_adjacent.mp hb).2

end Labels

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem one (h : (t₀,a₀) ∈ list D a n) :
    interval D a (LowerSet.Iio t₀) (LowerSet.Iic t₀) n = [a₀] := by
  rw [interval,Labels.single (ordered D a n) h]
  rfl

theorem none (h : ¬ ∃ b, (t₀,b) ∈ list D a n) :
    interval D a (LowerSet.Iio t₀) (LowerSet.Iic t₀) n = [] := by
  rw [interval,List.map_eq_nil_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨s,b⟩ v
  obtain ⟨u,rfl⟩ := Labels.during_adjacent.mp v
  exact h ⟨b,u⟩

theorem before (h : (t₀,a₀) ∈ list D a n) :
    vertex D a (LowerSet.Iio t₀) n = a₀.before := by
  have e : future D a (LowerSet.Iio t₀) n =
      a₀ :: future D a (LowerSet.Iic t₀) n := by
    rw [future,future,← Labels.sections (ordered D a n) (Labels.adjacent t₀),
        Labels.single (ordered D a n) h,List.singleton_append,List.map_cons]
  rw [vertex,e,boundaryVertex]

theorem after (h : (t₀,a₀) ∈ list D a n) :
    Passage (D n) (singular R) a₀.after (vertex D a (LowerSet.Iic t₀) n) [] := by
  have e := between D a (Labels.adjacent t₀) n
  rw [one D a h] at e
  cases e with
  | more _ _ l => exact l

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
