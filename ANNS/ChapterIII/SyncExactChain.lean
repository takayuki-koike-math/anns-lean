module

public import ANNS.ChapterIII.SyncResolutionOrder

/-! # ANNS III.2.71–72. Finite factorizations recording exactly the visible global labels -/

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

/-- A labelled, finite composite on a full inverse image. Each entry uses
the global blowup at that very label, restricted by a full square, with
a nonempty center. The last identification may be an isomorphism. -/
inductive ChainAt (s : OrderedBlowups π Z) (i : G ⟶ R) :
    {J N : LocRingSpC} → (J ⟶ G) → (N ⟶ J) → List ℚ → Prop
  | endIso {J N : LocRingSpC} {q : J ⟶ G} {p : N ⟶ J} (m : Over p ∅) : ChainAt s i q p []
  | blow {J N P : LocRingSpC} {q : J ⟶ G} {p : N ⟶ J} {f : P ⟶ N} {l : List ℚ} {t : ℚ}
      (d : Square i q (s.level (LowerSet.Iio t)).proj)
      (e : Square d.lift p (s.map (Labels.adjacent t)))
      (hit : (d.lift.val.base ⁻¹' s.center t).Nonempty)
      (tail : ChainAt s i (p ≫ q) f l) : ChainAt s i q (f ≫ p) (t::l)

theorem restricted_center
    (d : Square i q₀ (s₀.level (LowerSet.Iio t₀)).proj) :
    d.lift.val.base ⁻¹' s₀.center t₀ ⊆ q₀.val.base ⁻¹' (i.val.base ⁻¹' Z) := by
  intro y hy
  rw [mem_preimage,mem_preimage,← d.point]
  exact s₀.center_over t₀ hy

theorem full_hit (d : Square i q₀ (s₀.level (LowerSet.Iio t₀)).proj) :
    (d.lift.val.base ⁻¹' s₀.center t₀).Nonempty ↔ t₀ ∈ s₀.active (range i.val.base) := by
  rw [active_iff]
  constructor
  · exact fun ⟨x,h⟩ => ⟨_,d.full.le ⟨x,rfl⟩,h⟩
  rintro ⟨y,h,z⟩
  obtain ⟨x,rfl⟩ := d.above h
  exact ⟨x,z⟩

namespace ChainAt

theorem steps (a : s₀.ChainAt i q₀ p₀ l₀) :
    Steps p₀ (q₀.val.base ⁻¹' (i.val.base ⁻¹' Z)) l₀.length := by
  induction a with
  | endIso m => exact .iso m
  | @blow J N P q p f l t d e h a ih =>
    have k := stage_pull e (s₀.stage t)
    rw [List.length_cons,Nat.add_comm]
    exact (Steps.single k (restricted_center d)).comp ih

theorem pre_iso (a : s₀.ChainAt i q₀ p₀ l₀) (e : P ≅ N)
    (h : IsComplexSpace P) (hr : Reduced P) :
    s₀.ChainAt i q₀ (e.hom ≫ p₀) l₀ := by
  induction a with
  | endIso m =>
    have b := m.target
    have r := m.targetReduced
    obtain ⟨u,rfl⟩ := iso_of_empty m
    exact .endIso (iso_over h b hr r (e ≪≫ u))
  | blow d g k _ ih =>
    rw [← Category.assoc]
    exact .blow d g k (ih e)

end ChainAt

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
