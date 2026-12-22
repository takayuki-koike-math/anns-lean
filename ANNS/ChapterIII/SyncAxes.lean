module

public import ANNS.ChapterIII.SyncAway
public import ANNS.ChapterIII.MarkedLocalAxisWindow

/-! # ANNS III.2.71–72. Preservation of local transverse axes along an ordered history -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}
variable {Y₁ Y₂ : Set R.space} {X₀ X₁ : Set S.space}
    {r₁ : Route τ l} {s₁ : Route θ m}
    {α₁ : List (Set T.space)} {β₁ : List (Set L.space)}
variable {P₀ P₃ : Method} {d₀ : Dimension.Value}

/-- Each point of the marked locus has a local axis meeting the
currently active boundary transversally. Its order is part of the input. -/
def OrderedAxes (Γ : Comparisons R) (α : List (Set R.space)) (A : FiniteIdeal R)
    (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set R.space) (w : List ι),
    Boundary F ∧ Γ.Labels F ∧ Listing w ∧ w.map F = α ∧ AxesNear A n F

namespace OrderedAxes

theorem initial (Γ : Comparisons R) (h : IsComplexManifold R)
    (v : MaximalOrder A.ideal (n+1)) : OrderedAxes Γ [] A n :=
  ⟨Empty,inferInstance,_,[],Monomial.empty_boundary h,fun i => i.elim,
    ⟨List.nodup_nil,fun i => i.elim⟩,rfl,AxesNear.initial h v⟩

theorem ordered (v : OrderedAxes Γ α A n) : OrderedBoundary Γ α := by
  obtain ⟨ι,t,F,w,b,l,u,rfl,_⟩ := v
  exact ⟨ι,t,F,w,b,l,u,rfl⟩

theorem carry (v : OrderedAxes Γ α A n) (e : Γ.Generated)
    (x : History Γ h (covered α) K r) (f : r.Follow A (n+1) A₁) :
    OrderedAxes (Γ.carry π) (record r α) A₁ n := by
  induction r with
  | chart i =>
    obtain ⟨ι,t,F,w,b,l,u,rfl,y⟩ := v
    rw [show A₁ = A.pull i from f,record_map]
    exact ⟨ι,t,_,w,b.restrict i,l.pull e (.chart i),u,rfl,y.restrict i⟩
  | @blow R T π Z b =>
    obtain ⟨ι,t,F,w,d,l,u,rfl,y⟩ := v
    obtain ⟨a,rfl⟩ := f
    have z : Respects R (covered (w.map F)) Z := x.fits
    rw [u.covered_eq] at z
    have p := z d Subset.rfl
    rw [record_map]
    exact ⟨Option ι,inferInstance,_,_,d.adapted p b,l.after_blow e b x.invariant,
      u.option,rfl,y.blow d b a p⟩
  | @comp R T N π τ k l r t ih it =>
    obtain ⟨D,p,q⟩ := f
    obtain ⟨u,w,y⟩ := x
    have j : History Γ h (covered α) K r := ⟨u.1,w.1,y.1⟩
    have l := ih v e j p
    rw [← Comparisons.carry_comp,record]
    refine it (K := π.val.base ⁻¹' K) (h := r.manifold h) l (j.generated e) ?_ q
    rw [(j.boundary e v.ordered).2]
    exact ⟨u.2,w.2,y.2⟩

end OrderedAxes

structure Method.AtAxes (P₁ : Method) (d₀ : Dimension.Value) : Prop where
  solve : ∀ {R : LocRingSpC} {Γ : Comparisons R} {α : List (Set R.space)}
    {A : FiniteIdeal R} {K : Set R.space} {n : ℕ},
    Γ.Generated → ∀ v : OrderedAxes Γ α A n, Γ.Keeps A →
    (∀ x, localDim R x ≤ d₀) → IsCompact K →
    P₁.Solves Γ v.ordered.manifold α A (n+1) K

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
