module

public import ANNS.ChapterIII.SyncSharedAbove

/-! # ANNS III.2.71–72. Common restrictions of the ambient strict transforms -/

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

/-- All open identifications of the two ideal sheaves. -/
def sameIdeal (A : FiniteIdeal R) (B : FiniteIdeal S) :=
  Pairs.matching A B (fun _ : Empty => ∅) (fun _ : Empty => ∅)

namespace sameIdeal

theorem relates [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] (p : A.pull i = B.pull j) :
    (sameIdeal A B).relates i j :=
  Pairs.matching_pair p (funext fun x => x.elim)

theorem both (A : FiniteIdeal R) (B : FiniteIdeal S) : Mutual (sameIdeal A B) := by
  refine ⟨Pairs.generated_matching _ _ _ _,?_⟩
  rintro G j i k ⟨P,f,g,q,hf,hg,e,_,l,t⟩ _
  exact ⟨P,g,f,q,hg,hf,relates e,t,l⟩

theorem keeps (A : FiniteIdeal R) (B : FiniteIdeal S) : (sameIdeal A B).Keeps A B :=
  Pairs.keeps_matching _ _ _ _

theorem of_support [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] (p : PresentationOfSize A m)
    (q : PresentationOfSize B n)
    (u : i.val.base ⁻¹' A.ideal.support = j.val.base ⁻¹' B.ideal.support) :
    (sameIdeal A B).relates i j := by
  have e : extendIdeal i A.ideal = extendIdeal j B.ideal := by
    rw [← p.reduced,← q.reduced,IdentityGluing.vanishing_pull,
      IdentityGluing.vanishing_pull,u]
  exact relates (FiniteIdeal.ext fun x => congrArg (fun F : DefiningIdeal G => F.atPoint x) e)

end sameIdeal

theorem ProfileChain.shared {d₁ d₂ : ℕ}
    (v : ProfileChain n d₁ A r A₁) (u : ProfileChain n d₂ B s B₁)
    (p : PresentationOfSize A n) (q : PresentationOfSize B n)
    (x : Retains r K) (y : Retains s E) (h : w.FitsIn K E)
    (t : A.pull w.left = B.pull w.right) :
    ∃ d : w.Above π ρ, A₁.pull d.upper.left = B₁.pull d.upper.right := by
  have e := sameIdeal.both A B
  have j : (sameIdeal A B).Keeps A B := sameIdeal.keeps A B
  have l := v.compare u p q e j
  obtain ⟨d⟩ := l.shared x y h (sameIdeal.relates t)
  exact ⟨d,l.proper e.forward p q j v.proper u.proper (d.carry (sameIdeal.relates t))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
