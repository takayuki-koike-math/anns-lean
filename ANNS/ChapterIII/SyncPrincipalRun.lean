module

public import ANNS.ChapterIII.SyncGlobalSmoothing
public import ANNS.ChapterIII.MarkedExceptionalLog

/-! # ANNS III.2.71–72. Reading an invertible total ideal with simple normal crossings -/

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
attribute [local instance] LocalBlowups.Chart.opened
variable {C₀ D₀ : LocalBlowups.Chart Z} {σ : L ⟶ R}
    {A₀ : DefiningIdeal R} {c₀ d₀ : Compacts R.space}
    {P₁ : Compacts R.space → LocRingSpC} {f₀ : ∀ c, P₁ c ⟶ R}
    {M₁ : Compacts R.space → LocalBlowups.Chart Z}

structure PrincipalRun (h : IsComplexManifold R) (A : FiniteIdeal R)
    (K : Set R.space) (r : Route π k) : Prop where
  run : markedMethod.Run [] A 1 r
  history : History (ambientPairs A) h (covered []) K r

namespace PrincipalRun

theorem build (h : IsComplexManifold R) (c : IsCompact K) (u : Dense A.ideal.supportᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k), PrincipalRun h A K r := by
  have g : (ambientPairs A).Generated := Comparisons.generated_matching _ _
  have j : (ambientPairs A).Keeps A := Comparisons.keeps_matching _ _
  obtain ⟨T,π,k,r,b,d⟩ := marked_solve g (OrderedBoundary.empty _ h) j c
    (by decide : 0 < 1) (fun x _ => stalk_ne_bot u (A.ideal.finite_iff.mp A.finite x))
  exact ⟨T,π,k,r,b,d⟩

theorem principal (v : PrincipalRun h A K r) : Principalized A.ideal π := by
  obtain ⟨w,e⟩ := v.history.boundary (Comparisons.generated_matching _ _)
    (OrderedBoundary.empty _ h)
  have b := w.fixed.labelled.simple
  rw [e,covered_nil,Route.boundary,preimage_empty,empty_union] at b
  have t := v.run.ends.total_one h
  refine ⟨?_,?_⟩
  · change Modules.Invertible (A.pull π).ideal.asModule
    rw [t]
    exact r.exceptional_line h
  rw [← t,FiniteIdeal.support_pull] at b
  exact b

theorem within (v : PrincipalRun h A K r) : Within r A.ideal.support := by
  obtain ⟨_,w,_⟩ := v.run.ends
  rw [← locus_one]
  exact within_locus h w

theorem shared (v : PrincipalRun h A K r) (u : PrincipalRun h₁ B E s)
    (f : w.FitsIn K E) (t : A.pull w.left = B.pull w.right) :
    Nonempty (w.Above π ρ) := by
  have a := marked_compare v.run u.run (by decide) (sameIdeal.both A B)
    (sameIdeal.keeps _ _) .nil
  exact a.shared v.history.retains u.history.retains f (sameIdeal.relates t)

end PrincipalRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
