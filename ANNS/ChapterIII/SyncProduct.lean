module

public import ANNS.ChapterIII.SyncWithin

/-! # ANNS III.2.71–72. Comparison of ideal operations and of exceptional factors -/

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

namespace Pairs.Keeps

theorem one (a : Pairs R S) : a.Keeps 1 1 := by
  intro G i j _ _ _
  rw [FiniteIdeal.pull_one,FiniteIdeal.pull_one]

theorem mul (v : a.Keeps A B) (w : a.Keeps M H₁) : a.Keeps (A*M) (B*H₁) := by
  intro G i j _ _ e
  rw [FiniteIdeal.pull_mul,FiniteIdeal.pull_mul,v e,w e]

theorem sup (v : a.Keeps A B) (w : a.Keeps M H₁) : a.Keeps (A⊔M) (B⊔H₁) := by
  intro G i j _ _ e
  rw [FiniteIdeal.pull_sup,FiniteIdeal.pull_sup,v e,w e]

theorem pow (v : a.Keeps A B) (n : ℕ) : a.Keeps (A^n) (B^n) := by
  intro G i j _ _ e
  rw [FiniteIdeal.pull_pow,FiniteIdeal.pull_pow,v e]

theorem mix (v : a.Keeps A B) (w : a.Keeps M H₁) (n m : ℕ) : a.Keeps (A.mix n M m) (B.mix n H₁ m) :=
  sup (pow v _) (pow w _)

theorem joint (v : a.Keeps A B) (w : a.Keeps M H₁) (n : ℕ) : a.Keeps (A.joint n M) (B.joint n H₁) :=
  sup v (pow w _)

theorem order (v : a.Keeps A B) (n : ℕ) : a.Fixed (locus A.ideal n) (locus B.ideal n) := by
  intro G i j _ _ e
  rw [← FiniteIdeal.locus_pull,← FiniteIdeal.locus_pull,v e]

theorem support (v : a.Keeps A B) : a.Fixed A.ideal.support B.ideal.support := by
  rw [← locus_one,← locus_one]
  exact v.order _

theorem cancel (v : a.Keeps (A*M) (B*H₁)) (w : a.Keeps A B)
    (p : Modules.Invertible B.ideal.asModule) : a.Keeps M H₁ := by
  intro G i j _ _ l
  have t := v l
  rw [FiniteIdeal.pull_mul,FiniteIdeal.pull_mul,w l] at t
  exact FiniteIdeal.cancel (invertible_pull j p) t

theorem unit (v : a.Fixed A.ideal.support ∅) : a.Keeps A 1 := by
  intro G i j _ _ l
  rw [FiniteIdeal.pull_one]
  apply (FiniteIdeal.one_iff _).mp
  rw [locus_one,FiniteIdeal.support_pull,v l,preimage_empty]

end Pairs.Keeps

theorem stage_exceptional (e : a.Generated) (v : a.Fixed Z W)
    (h : IsComplexManifold R) (g₀ : IsComplexManifold S) (b : Stage π Z) (c : Stage ρ W) :
    (a.carry π ρ).Keeps ((Route.blow b).exceptionalProduct h)
      ((Route.blow c).exceptionalProduct g₀) := by
  intro G f g _ _ l
  apply FiniteIdeal.ext
  intro x
  change (extendIdeal f (exceptional π Z)).atPoint x = (extendIdeal g (exceptional ρ W)).atPoint x
  rw [exceptional_reduced b h,exceptional_reduced c g₀,
    IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull]
  exact congrArg (fun U : Set G.space => (vanishing G U).atPoint x)
    (v.pull e π (.blow c) l)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
