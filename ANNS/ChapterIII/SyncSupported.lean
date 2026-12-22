module

public import ANNS.ChapterIII.SyncDisplayed

/-! # ANNS III.2.71–72. Compatible resolution of an invertible ideal supported in the boundary -/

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
variable {i₀ : ι} {j₀ : σ} {d₁ d₂ : ℕ}

/-- Choose the chart and its bound on generic multiplicities locally.
The resolution of the resulting display is independent of those choices
on common opens. -/
def supported : Method := displayed.window

theorem supported_agrees : supported.Agrees supported :=
  displayed_agrees.window

theorem supported_solves (q : OrderedBoundary Γ α) (g : Γ.Generated)
    (x : Γ.Keeps A) (a : Modules.Invertible A.ideal.asModule)
    (v : A.ideal.support ⊆ covered α) (hc : IsCompact K) (hm : 0 < m) :
    supported.Solves Γ q.manifold α A m K := by
  obtain ⟨U,σ,t,D₀,b,hU,w,y⟩ := Divisorial.simultaneous q.fixed.labelled.simple hc
  obtain ⟨u,f⟩ := y A a v
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hU
  apply Method.Solves.window q.manifold i g q e
  obtain ⟨r,h⟩ := q.pull g i
  obtain ⟨ι,l,F,z,c,r,p,s⟩ := r
  rw [← s] at h ⊢
  rw [p.covered_eq F] at h
  let d := ∑ j, u j
  have l₀ : ∀ j, u j ≤ d := fun j => Finset.single_le_sum (f := u)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have t₀ := splitAt_of_single c b (h.trans w.symm) l₀ f
  exact t₀.solves hm p (g.chart i) r (x.pull g (.chart i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
