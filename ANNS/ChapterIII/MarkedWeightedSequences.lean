module

public import ANNS.ChapterIII.MarkedEquivalence

/-! # ANNS III.2.71–72. Conjunction, scaling and congruence of marked tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}

namespace Route

theorem ends_pow (h : IsComplexManifold R) (hd : 0 < d) :
    r.Ends (A ^ d) (n*d) Y ↔ r.Ends A n Y := by
  constructor
  · rintro ⟨F,f,rfl⟩
    obtain ⟨D,g,rfl⟩ := f.root h hd
    rw [FiniteIdeal.locus_pow (r.manifold h) _ n hd]
    exact g.ends
  rintro ⟨D,g,rfl⟩
  exact ⟨_,g.pow d,FiniteIdeal.locus_pow (r.manifold h) _ n hd⟩

theorem ends_sup : r.Ends (A ⊔ B) n Y ↔
    ∃ U V, r.Ends A n U ∧ r.Ends B n V ∧ Y = U ∩ V := by
  constructor
  · rintro ⟨F,f,rfl⟩
    obtain ⟨D,E,u,v,rfl⟩ := f.split_sup
    exact ⟨_,_,u.ends,v.ends,FiniteIdeal.locus_sup _ _ _⟩
  rintro ⟨U,V,⟨D,u,rfl⟩,⟨E,v,rfl⟩,rfl⟩
  exact ⟨_,u.sup v,FiniteIdeal.locus_sup _ _ _⟩

theorem ends_mix (h : IsComplexManifold R) (hn : 0 < n) (hm : 0 < m) :
    r.Ends (A.mix n B m) (n*m) Y ↔ ∃ U V, r.Ends A n U ∧ r.Ends B m V ∧ Y = U ∩ V := by
  constructor
  · rintro ⟨F,f,rfl⟩
    obtain ⟨D,E,u,v,rfl⟩ := f.split_mix h hn hm
    exact ⟨_,_,u.ends,v.ends,FiniteIdeal.locus_mix (r.manifold h) hn hm⟩
  rintro ⟨U,V,⟨D,u,rfl⟩,⟨E,v,rfl⟩,rfl⟩
  exact ⟨_,u.mix v,FiniteIdeal.locus_mix (r.manifold h) hn hm⟩

end Route

namespace Equivalent

theorem power (A : FiniteIdeal R) (n : ℕ) (h : IsComplexManifold R) (hd : 0 < d) :
    Equivalent (A ^ d) (n*d) A n := fun _ _ => Route.ends_pow h hd

theorem mix (h : IsComplexManifold R) {t : ℕ} (e : Equivalent A n B m)
    (g : Equivalent C d H₁ t) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (ht : 0 < t) :
    Equivalent (A.mix n C d) (n*d) (B.mix m H₁ t) (m*t) := by
  intro T π k r Y
  rw [Route.ends_mix h hn hd,Route.ends_mix h hm ht]
  simp only [e r,g r]

theorem sup (e : Equivalent A n B m) (g : Equivalent C n H₁ m) :
    Equivalent (A ⊔ C) n (B ⊔ H₁) m := by
  intro T π k r Y
  rw [Route.ends_sup,Route.ends_sup]
  simp only [e r,g r]

end Equivalent

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
