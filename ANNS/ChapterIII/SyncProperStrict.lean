module

public import ANNS.ChapterIII.SyncProperPath

/-! # ANNS III.2.71–72. The full exceptional product and uniqueness of reduced strict transforms -/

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
variable {J₀ : FiniteIdeal R} {C₀ : FiniteIdeal T} {D₀ : FiniteIdeal L}
    {A₂ : FiniteIdeal N} {B₂ : FiniteIdeal Q}

namespace ProperPath

theorem along (v : ProperPath r A C) (h : IsComplexManifold R)
    (p : StrictData J₀ A M) :
    StrictData (J₀.pull π) C (M.pull π * r.exceptionalProduct h) := by
  induction r with
  | chart i =>
    rw [Route.exceptional_chart,mul_one]
    rw [show C = A.pull i from v]
    exact p.chart i
  | blow b =>
    rw [v.2]
    exact p.blow b h
  | comp r t ih it =>
    obtain ⟨_,l,u⟩ := v
    rw [Route.exceptional_comp,FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,
      ← mul_assoc,← FiniteIdeal.pull_mul]
    exact it u (r.manifold h) (ih l h p)

theorem data (v : ProperPath r A C) (p : PresentationOfSize A m) :
    StrictData (A.pull π) C (r.exceptionalProduct p.manifold) := by
  have y := v.along p.manifold (StrictData.start p.reduced)
  rwa [FiniteIdeal.pull_one,one_mul] at y

end ProperPath

theorem strict_eq {A₀ : FiniteIdeal R} (u : StrictData M A J₀) (v : StrictData M A₀ J₀) : A = A₀ := by
  have e : A.ideal.support = A₀.ideal.support := by
    rw [← u.dense,← v.dense]
    apply congrArg closure
    ext x
    by_cases h : x ∈ J₀.ideal.support
    · simp [h]
    rw [Set.mem_sdiff,Set.mem_sdiff,A.ideal.mem_support,A₀.ideal.mem_support]
    change A.atPoint x ≠ ⊤ ∧ _ ↔ A₀.atPoint x ≠ ⊤ ∧ _
    rw [u.outside x h,v.outside x h]
  have f : A.ideal = A₀.ideal := u.reduced.symm.trans
    ((congrArg (vanishing _) e).trans v.reduced)
  exact FiniteIdeal.ext fun x => congrArg (fun I : DefiningIdeal _ => I.atPoint x) f

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
