module

public import ANNS.ChapterIII.SyncCutRows

/-! # ANNS III.2.71–72. Comparing sequences arising from any common lower resolution method -/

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

/-- The ambient history is obtained by lifting an actual execution
with coefficient ideal C on the chosen hypersurface M. -/
def SliceCall (P₁ : Method) (M C : FiniteIdeal R) (α : List (Set R.space)) (m : ℕ)
    (r : Route π k) : Prop :=
  ∃ (U : LocRingSpC) (φ : U ⟶ M.ideal.object) (d : ℕ) (t : Route φ d) (x₁ : SliceData T U),
    P₁.Run (onSlice M α) (C.pull M.ideal.inclusionMap) m t ∧
    Lifts SliceData.rule (SliceData.start M) x₁ r t

theorem SliceCall.compare (x : SliceCall P₁ M C α m r) (y : SliceCall P₂ H₁ D β m s)
    (v : P₁.Agrees P₂) (p : Mutual a) (h : IsComplexManifold R) (g : IsComplexManifold S)
    (hm : 0 < m) (w : a.Keeps M H₁) (e : a.Keeps C D) (q : Rows a α β) :
    Together a r s := by
  obtain ⟨U,φ,d,t,x₁,u,f⟩ := x
  obtain ⟨V,ψ,j,t₁,y₁,u₁,f₁⟩ := y
  have z := v.compare u u₁ hm (Pairs.mutual_cut w) (e.cut M H₁) (q.cut M H₁)
  exact ((SliceData.related_start p h g w).compare f f₁ z).1

theorem Pairs.Keeps.coefficient (v : a.Keeps A B)
    (h : IsComplexManifold R) (g : IsComplexManifold S) (n : ℕ) :
    a.Keeps (A.coefficient h n) (B.coefficient g n) := by
  intro G i j _ _ t
  rw [FiniteIdeal.coefficient_open,FiniteIdeal.coefficient_open,v t]

theorem Pairs.Keeps.equations (v : a.Fixed M.ideal.support H₁.ideal.support)
    (h : IsComplexManifold R) (g : IsComplexManifold S)
    (m : SimpleEquation M) (l : SimpleEquation H₁) : a.Keeps M H₁ := by
  intro G i j _ _ t
  apply FiniteIdeal.ext
  intro z
  change (extendIdeal i M.ideal).atPoint z = (extendIdeal j H₁.ideal).atPoint z
  rw [← m.reduced h,← l.reduced g,IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull,v t]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
