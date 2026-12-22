module

public import ANNS.ChapterIII.SyncGeneric

/-! # ANNS III.2.71–72. Exhaustion of the generic orders on a monomial chart -/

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

def NoMore (F : ι → Set R.space) (A : FiniteIdeal R) (d : ℕ) : Prop :=
  ∀ i n, d < n → closure (stratumOrder F A i n) = ∅

theorem noMore_of_single [Fintype ι] [Fintype σ] {D₀ : σ → Set R.space}
    (h : Boundary F) (g : Boundary D₀)
    (l : selected F Finset.univ = selected D₀ Finset.univ)
    (v : ∀ j, b j ≤ d) : NoMore F (single g b) d := by
  intro i n t
  suffices stratumOrder F (single g b) i n = ∅ by rw [this,closure_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have y : through F x = {i} := hx.1
  have u : x ∈ F i := y.ge (mem_singleton i)
  obtain ⟨j,_,w⟩ := l.le (show x ∈ selected F Finset.univ from ⟨i,Finset.mem_univ _,u⟩)
  have a := ((stratumOrder_iff h g l b (i := i) (j := j) (fun _ => w) n).mp hx).2
  exact t.not_ge (a.le.trans (v j))

/-- A finite display of the generic multiplicities, including the
certificate that omitted higher layers are all empty. -/
structure SplitAt [Fintype ι] (F : ι → Set R.space) (A : FiniteIdeal R) (d : ℕ) : Prop where
  original : Boundary F
  bound : NoMore F A d
  axes : Boundary (layers F A d)
  support : selected (layers F A d) Finset.univ = selected F Finset.univ
  value : A = single axes (fun j => j.2.val)

theorem splitAt_of_single [Fintype ι] [Fintype σ] {D₀ : σ → Set R.space}
    (h : Boundary F) (g : Boundary D₀)
    (l : selected F Finset.univ = selected D₀ Finset.univ)
    (v : ∀ j, b j ≤ d) (a : A = single g b) : SplitAt F A d := by
  subst A
  obtain ⟨t,s,r⟩ := layers_display h g l b v rfl
  exact ⟨h,noMore_of_single h g l v,t,s,r⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
