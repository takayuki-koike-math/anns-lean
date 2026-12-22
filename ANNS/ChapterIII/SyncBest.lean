module

public import ANNS.ChapterIII.SyncBit

/-! # ANNS III.2.71–72. Intrinsic priority and uniqueness of the highest ranked face -/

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

/-- The choice of a centre is independent of the bound used in the
termination proof. First minimize the number of labels, then maximize
the total exponent, breaking ties in the order of the boundary. -/
structure Best (μ : Faces ι) (e : ι → ℕ) (m : ℕ) (w : List ι) (I : Finset ι) : Prop where
  ok : Eligible μ e m I
  size : ∀ J, Eligible μ e m J → I.card ≤ J.card
  weight : ∀ J, Eligible μ e m J → I.card = J.card → (∑ i ∈ J, e i) ≤ ∑ i ∈ I, e i
  order : ∀ J, Eligible μ e m J → I.card = J.card → (∑ i ∈ I, e i) = ∑ i ∈ J, e i →
    bits w J ≤ bits w I

theorem best_of_top (hm : 0 < m) (v : ∀ i, e i ≤ N₀) (g : Bounded μ e m N₀ p)
    (t : I ∈ topFaces μ e m N₀ p)
    (o : ∀ J ∈ topFaces μ e m N₀ p, bits w J ≤ bits w I) : Best μ e m w I := by
  obtain ⟨c,h⟩ := t
  refine ⟨c,?_,?_,?_⟩
  · intro J a
    by_contra! s
    have r : m - I.card + 1 ≤ m - J.card := by have := c.small; omega
    have y := Nat.mul_le_mul_right (N₀+1) r
    rw [Nat.succ_mul] at y
    obtain ⟨i,hi⟩ := c.nonempty hm
    have z := (g.exceptional v c h hi).trans_le (v i)
    rw [divideAt] at z
    have q := (g J a).trans h
    have f := a.weight
    unfold priority at q
    omega
  · intro J a r
    have q := (g J a).trans h
    rw [priority,priority,r] at q
    exact Nat.le_of_add_le_add_left q
  intro J a r f
  apply o J
  refine ⟨a,h.trans ?_⟩
  rw [priority,priority,r,f]

theorem exists_best_top [Finite ι] (hm : 0 < m) (w : List ι) (v : ∀ i, e i ≤ N₀)
    (g : Bounded μ e m N₀ p) (s : (topFaces μ e m N₀ p).Nonempty) :
    ∃ I, Best μ e m w I ∧ p ≤ priority N₀ m e I := by
  let _ : Finite (Finset ι) :=
    Finite.of_injective (fun C : Finset ι => (C : Set ι)) Finset.coe_injective
  have fin := Set.toFinite (topFaces μ e m N₀ p)
  obtain ⟨I,t,o⟩ := Finset.exists_max_image fin.toFinset (bits w)
    (by obtain ⟨i,hi⟩ := s; exact ⟨_,fin.mem_toFinset.mpr hi⟩)
  have h := fin.mem_toFinset.mp t
  exact ⟨I,best_of_top hm v g h (fun J u => o _ (fin.mem_toFinset.mpr u)),h.2⟩

theorem Best.unique (l : Listing w) (c : Best μ e m w I) (d : Best μ e m w J) : I = J := by
  have r := le_antisymm (c.size _ d.ok) (d.size _ c.ok)
  have f := le_antisymm (d.weight _ c.ok r.symm) (c.weight _ d.ok r)
  exact l.eq_of_bits (le_antisymm (d.order _ c.ok r.symm f.symm) (c.order _ d.ok r f))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
