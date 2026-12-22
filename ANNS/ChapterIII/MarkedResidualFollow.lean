module

public import ANNS.ChapterIII.MarkedResidualBound

/-! # ANNS III.2.71–72. Propagation and strict descent of the residual bound -/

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}

theorem Route.Follow.next_locus (f : r.Follow A n D) (h : IsComplexManifold R) :
    locus D.ideal (n+1) ⊆ π.val.base ⁻¹' locus A.ideal (n+1) := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f,A.locus_pull]
  | blow b =>
    obtain ⟨a,rfl⟩ := f
    exact a.order_drop h A.finite b le_rfl
  | comp r s ih il =>
    obtain ⟨B,p,q⟩ := f
    exact (il q (r.manifold h)).trans (preimage_mono (ih p h))

theorem ResidualBound.follow (a : ResidualBound A n B m) (h : IsComplexManifold R)
    (v : r.Follow A n D) (w : r.Follow B m E) : ResidualBound D n E m :=
  fun _ hx u => a _ (v.loci h hx) (w.next_locus h u)

theorem ResidualBound.lower_iff (h : IsComplexManifold R) (hn : 0 < n) :
    ResidualBound A n B m ↔ locus (A.mix n B (m+1)).ideal (n*(m+1)) = ∅ := by
  rw [FiniteIdeal.locus_mix h hn (Nat.succ_pos _),eq_empty_iff_forall_notMem]
  exact ⟨fun f _ e => f _ e.1 e.2,fun f x hx hy => f x ⟨hx,hy⟩⟩

theorem Route.Ends.residual (f : r.Ends (A.mix n B (m+1)) (n*(m+1)) ∅)
    (g : IsComplexManifold R) (hn : 0 < n) :
    ∃ D E, r.Follow A n D ∧ r.Follow B (m+1) E ∧ ResidualBound D n E m := by
  obtain ⟨F,v,e⟩ := f
  obtain ⟨D,E,u,w,rfl⟩ := v.split_mix g hn (Nat.succ_pos _)
  exact ⟨D,E,u,w,(ResidualBound.lower_iff (r.manifold g) hn).mpr e⟩

theorem Route.zero (r : Route π k) (A : FiniteIdeal R) : r.Follow A 0 (A.pull π) := by
  induction r with
  | chart i => exact chart_follow A 0 i
  | @blow _ _ _ Z b =>
    have v : AlongCenter A.ideal Z 0 := by
      intro x
      rw [pow_zero,Ideal.one_eq_top]
      exact le_top
    refine ⟨v,?_⟩
    symm
    apply FiniteIdeal.up_eq
    intro y
    rw [pow_zero,one_mul]
  | comp r s ih il =>
    rw [FiniteIdeal.pull_comp]
    exact (ih _).comp (il _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
