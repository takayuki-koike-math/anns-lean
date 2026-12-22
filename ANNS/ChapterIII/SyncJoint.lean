module

public import ANNS.ChapterIII.SyncAxes

/-! # ANNS III.2.71–72. Separating the marked locus from the leading boundary label -/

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

/-- Processing a single old label. Its strict transform is disjoint
from the new marked locus, everywhere on the resulting space. -/
structure JointRun (P₁ : Method) (n : ℕ) (Z : Set R.space) (α : List (Set R.space))
    (A : FiniteIdeal R) (r : Route π k) (A₁ : FiniteIdeal T) : Prop where
  manifold : IsComplexManifold R
  step : ∃ M : FiniteIdeal R, SimpleEquation M ∧ M.ideal.support = Z ∧
    ContactRun P₁ n α M (A.joint (n+1) M) r
  follow : r.Follow A (n+1) A₁
  separated : Disjoint (locus A₁.ideal (n+1)) (r.strictImage Z)

namespace JointRun

theorem of_contact (h : IsComplexManifold R) (v : SimpleEquation M)
    (u : ContactRun P₁ n α M (A.joint (n+1) M) r) :
    ∃ A₁, JointRun P₁ n M.ideal.support α A r A₁ := by
  obtain ⟨D,p,e⟩ := u.ends
  obtain ⟨B,N,f,w,rfl⟩ := p.split_joint h (Nat.succ_pos _)
  rw [FiniteIdeal.joint_locus _ _ (r.manifold h) (Nat.succ_pos _)] at e
  refine ⟨B,h,⟨M,v,rfl,u⟩,f,?_⟩
  rw [(w.simple h v).2,disjoint_iff_inter_eq_empty]
  exact e

theorem solve (p : OrderedBoundary Γ (Z :: α)) (sol : P₁.AtOrder d)
    (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (e : Γ.Generated) (j : Γ.Keeps A) (n : ℕ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (A₁ : FiniteIdeal T),
      JointRun P₁ n Z α A r A₁ ∧ History Γ p.manifold (covered (Z :: α)) K r := by
  obtain ⟨M,w,m,rfl⟩ := p.label.equation
  obtain ⟨T,π,k,r,u,x⟩ := ContactRun.solve (FiniteIdeal.joint_contact (M := M) A n p.manifold w) p sol hd hc e (j.joint m _)
  obtain ⟨D,t⟩ := of_contact p.manifold w u
  rw [covered_cons]
  exact ⟨T,π,k,r,D,t,x⟩

end JointRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
