module

public import ANNS.ChapterIII.MarkedRouteProducts

/-! # ANNS III.2.71–72. Recovering admissible sequences from sums and positive powers -/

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

namespace Route.Follow

theorem split_sup (f : r.Follow (A ⊔ B) n F₁) :
    ∃ D E, r.Follow A n D ∧ r.Follow B n E ∧ F₁ = D ⊔ E := by
  induction r with
  | chart i =>
    exact ⟨_,_,chart_follow _ _ i,chart_follow _ _ i,
      Eq.trans f (FiniteIdeal.pull_sup A B i)⟩
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    have u := FiniteIdeal.along (A := A) le_sup_left a
    have v := FiniteIdeal.along (A := B) le_sup_right a
    exact ⟨_,_,blow_follow t u,blow_follow t v,FiniteIdeal.up_sup t u v⟩
  | comp _ _ ih il =>
    obtain ⟨C,u,v⟩ := f
    obtain ⟨P,Q,g,k,rfl⟩ := ih u
    obtain ⟨M,N,l,p,rfl⟩ := il v
    exact ⟨M,N,g.comp l,k.comp p,rfl⟩

theorem root (f : r.Follow (A ^ d) (n*d) F₁) (h : IsComplexManifold R) (hd : 0 < d) :
    ∃ D, r.Follow A n D ∧ F₁ = D ^ d := by
  induction r with
  | chart i => exact ⟨_,chart_follow _ _ i,Eq.trans f (FiniteIdeal.pull_pow A i d)⟩
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    have w := a.locus_subset t.smooth.1
    rw [FiniteIdeal.locus_pow h A n hd] at w
    have e := (centre_iff h A.finite t.smooth).mpr w
    exact ⟨_,blow_follow t e,FiniteIdeal.up_pow t e d⟩
  | comp u _ ih il =>
    obtain ⟨C,v,w⟩ := f
    obtain ⟨B,k,rfl⟩ := ih v h
    obtain ⟨M,g,rfl⟩ := il w (u.manifold h)
    exact ⟨M,k.comp g,rfl⟩

theorem split_mix (f : r.Follow (A.mix n B m) (n*m) F₁) (h : IsComplexManifold R)
    (hn : 0 < n) (hm : 0 < m) :
    ∃ D E, r.Follow A n D ∧ r.Follow B m E ∧ F₁ = D.mix n E m := by
  unfold FiniteIdeal.mix at f
  obtain ⟨M,N,e,g,rfl⟩ := f.split_sup
  rw [Nat.mul_comm n m] at g
  obtain ⟨D,u,rfl⟩ := e.root h hm
  obtain ⟨E,v,rfl⟩ := g.root h hn
  exact ⟨D,E,u,v,rfl⟩

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
