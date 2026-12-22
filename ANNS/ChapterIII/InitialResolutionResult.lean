module

public import ANNS.ChapterIII.InitialResolutionIsolation

/-! # ANNS III.2.71–72. Log resolution near any compact set under local initial form tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction Separated
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing

theorem isolated_of_tests (h : IsComplexSpace R)
    (f : ∀ x ∈ K ∩ I.support, InitialAt I x ∨ ∃ m, ReducesPower (I.atPoint x) m) :
    IsolatedAlong I.support K := by
  intro x hx
  rcases f x hx with a|⟨m,hm⟩
  · exact a.isolated hx.2
  exact reduction_isolated h hx.2 hm

theorem initial_steps (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (f : ∀ x ∈ K ∩ I.support, InitialAt I x ∨ ∃ m, ReducesPower (I.atPoint x) m) :
    (K ∩ I.support).Finite ∧
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ I.support = K ∩ I.support ∧
      ∃ (T : LocRingSpC) (φ : T ⟶ R.restrict U) (m : ℕ),
        m ≤ (K ∩ I.support).ncard ∧ Steps φ (Resolution.restrict I U).support m ∧
          LogResolution (Resolution.restrict I U) φ := by
  have a := Base.manifold h hi hn
  have d := isolated_of_tests a.space f
  have u := bounded_near a hc d (fun x hx => bound_one h hi hn d hx (f x hx))
  rw [Nat.mul_one] at u
  exact ⟨finite_along (analytic_closed a.analytic) hc d,u⟩

theorem initial_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (f : ∀ x ∈ K ∩ I.support, InitialAt I x ∨ ∃ m, ReducesPower (I.atPoint x) m) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          Crossings.HasSNC (toWeil a.smooth D) := by
  obtain ⟨_,U,hu,_,T,π,_,_,_,a⟩ := initial_steps h hi hn hc f
  exact ⟨U,hu,T,π,a,a.formula_168⟩

theorem compact_support_steps (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact I.support)
    (f : ∀ x ∈ I.support, InitialAt I x ∨ ∃ m, ReducesPower (I.atPoint x) m) :
    ∃ (T : LocRingSpC) (φ : T ⟶ R) (m : ℕ), m ≤ I.support.ncard ∧
      Steps φ I.support m ∧ LogResolution I φ := by
  have a := Base.manifold h hi hn
  have d : IsolatedAlong I.support I.support := isolated_of_tests a.space (fun x hx => f x hx.2)
  have hf : I.support.Finite := hc.finite
    (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => d x ⟨hx,hx⟩)
  obtain ⟨T,φ,m,hm,s,k⟩ := bounded_finite a hf (fun _ => 1)
    (fun x hx => bound_one h hi hn d ⟨hx,hx⟩ (f x hx))
  refine ⟨T,φ,m,?_,s,k⟩
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_one,Set.ncard_eq_toFinset_card _ hf] using hm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
