module

public import ANNS.ChapterIII.SyncWeighted

/-! # ANNS III.2.71–72. Transfer of eligible faces through a common chart -/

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

theorem Subsets.eligible (v : Subsets a F e w B₀ b z I I₁) (d : Listing w) (c : Listing z)
    (g : Eligible (faces F) e m I) (t : ¬ a.Fixed (Monomial.stratum F I) ∅) :
    Eligible (faces B₀) b m I₁ := by
  obtain ⟨x,hx⟩ := Pairs.Fixed.meets (v.strata d c) t
  unfold Subsets at v
  have u : (∑ i ∈ I, e i) = ∑ j ∈ I₁, b j := v.sum d c (fun _ _ h => h.2)
  exact ⟨⟨_,⟨x,rfl⟩,mem_stratum.mp hx⟩,(v.card d c).symm.le.trans g.small,g.weight.trans u.le⟩

theorem Weighted.transfer (v : Weighted a F e w B₀ b z) (d : Listing w) (c : Listing z)
    (g : Eligible (faces F) e m I) (t : ¬ a.Fixed (Monomial.stratum F I) ∅) :
    ∃ I₁, Subsets a F e w B₀ b z I I₁ ∧ Eligible (faces B₀) b m I₁ := by
  unfold Weighted at v
  obtain ⟨I₁,_,s⟩ := v.translate c.nodup (present t)
  exact ⟨I₁,s,Subsets.eligible s d c g t⟩

theorem Weighted.off (v : Weighted a F e w B₀ b z) (d : Listing w) (c : Listing z)
    (g : Eligible (faces F) e m I) (h : Below (faces B₀) b m) :
    a.Fixed (Monomial.stratum F I) ∅ := by
  by_contra t
  obtain ⟨I₁,_,s⟩ := v.transfer d c g t
  exact below_iff.mp h _ s

/-- If both selected strata are visible on the common charts, their
restrictions agree and the next exceptional exponents are equal. The two
witnesses to visibility need not lie on the same chart. -/
theorem Weighted.centres (v : Weighted a F e w B₀ b z) (d : Listing w) (c : Listing z)
    (f : Best (faces F) e m w I) (g : Best (faces B₀) b m z J₁)
    (t : ¬ a.Fixed (Monomial.stratum F I) ∅)
    (u : ¬ a.Fixed ∅ (Monomial.stratum B₀ J₁)) :
    a.Fixed (Monomial.stratum F I) (Monomial.stratum B₀ J₁) ∧
      divideAt I e m none = divideAt J₁ b m none := by
  unfold Weighted at v
  have y : ¬ a.flip.Fixed (Monomial.stratum B₀ J₁) ∅ := fun h => u h.flip
  obtain ⟨J,I₁,r⟩ := v.two d.nodup c.nodup (present t) (fun j l => present y j l.flip)
  have k : Subsets a F e w B₀ b z I I₁ := r.first
  have l : Subsets a F e w B₀ b z J J₁ := r.second
  obtain ⟨_,rfl,p⟩ := f.matching d c g r (fun _ _ h => h.2)
    (l.flip.eligible c d g.ok y) (k.eligible d c f.ok t)
  exact ⟨k.strata d c,by rw [divideAt,divideAt,p]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
