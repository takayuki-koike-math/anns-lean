module

public import ANNS.ChapterIII.SyncSelectionPair

/-! # ANNS III.2.71–72. Simultaneous control of the trimmed ideal and the jet tests -/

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

abbrev weightOf (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ) :=
  (recipe m H₀ k₀).degree

abbrev markOf (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ) :=
  weightOf m H₀ k₀ * weightOf m H₀ k₀

namespace Band

variable (b)

def guide : FiniteIdeal R :=
  b.raw.mix (weightOf m H₀ k₀) b.trimmed (weightOf m H₀ k₀)

theorem marker : Marker b.space.manifold (ambientPairs A) A H₀ k₀
    (rowCount m k₀) b.raw (weightOf m H₀ k₀) :=
  jetMark_marker _ _ _ _ (Comparisons.keeps_matching _ _) b.space.dense

include b in
theorem positive : 0 < weightOf m H₀ k₀ := b.marker.positive

include b in
theorem mark_pos : 0 < markOf m H₀ k₀ := Nat.mul_pos b.positive b.positive

theorem paired_guide (c : Band B m H₀ k₀) (e : a.Keeps A B) : a.Keeps b.guide c.guide :=
  Pairs.Keeps.mix (b.paired_raw c e) (b.paired_trimmed c e) _ _

theorem kept (e : Γ.Keeps A) : Γ.Keeps b.guide :=
  b.paired_guide b (a := Pairs.self Γ) e

theorem dense : Dense b.guide.ideal.supportᶜ :=
  Mixture.dense_mix b.space.manifold b.marker.dense b.positive b.positive b.trimmed

theorem supported : b.guide.ideal.support ⊆ {x | ranks A x = H₀} := by
  intro x hx
  apply b.active
  rw [DefiningIdeal.mem_support] at hx ⊢
  intro u
  apply hx
  change b.guide.atPoint x = ⊤
  rw [guide,FiniteIdeal.mix,FiniteIdeal.sup_at,FiniteIdeal.pow_at,FiniteIdeal.pow_at,
    show b.trimmed.atPoint x = ⊤ from u,← Ideal.one_eq_top,one_pow,Ideal.one_eq_top,sup_top_eq]

theorem solve (g : Γ.Generated) (e : Γ.Keeps A) (v : IsCompact K) :
    markedMethod.Solves Γ b.space.manifold [] b.guide (markOf m H₀ k₀) K :=
  marked_solve g (OrderedBoundary.empty Γ b.space.manifold) (b.kept e) v b.mark_pos
    fun x _ => stalk_ne_bot b.dense (b.guide.ideal.finite_iff.mp b.guide.finite x)

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
