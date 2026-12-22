module

public import ANNS.ChapterIII.SyncStageMarked

/-! # ANNS III.2.71–72. Recording a particular realization of a descended sequence -/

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
variable {p : A.carrierSpace ⟶ P} {q₀ : B.carrierSpace ⟶ Q}
    {p₁ : A₁.carrierSpace ⟶ U} {q₁ : B₁.carrierSpace ⟶ V}
    {x : A.carrierSpace.space} {y : B.carrierSpace.space}
    {x₁ : A₁.carrierSpace.space} {y₁ : B₁.carrierSpace.space}
    {c : SharedOpen A.carrierSpace B.carrierSpace}
variable {α : SheetPresentation n R P} {β : SheetPresentation n S Q}
    {α₁ : SheetPresentation n T U} {β₁ : SheetPresentation n L V}
    {α₂ : SheetPresentation n N X} {β₂ : SheetPresentation n O Y}
    {I : Set P.space} {J₀ : Set Q.space}

/-- Bundle the projection and its actual finite history. -/
structure Sequence (R T : LocRingSpC) where
  proj : T ⟶ R
  length : ℕ
  route : Route proj length

namespace Sequence

def chart (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] : Sequence R T :=
  ⟨i,0,.chart i⟩

def blow (b : Stage π Z) : Sequence R T := ⟨π,1,.blow b⟩

def comp (x : Sequence R T) (y : Sequence T N) : Sequence R N :=
  ⟨y.proj ≫ x.proj,x.length+y.length,x.route.comp y.route⟩

end Sequence

variable {u₀ : Sequence P U} {v₀ : Sequence Q V}

/-- Exact histories realizing the descent. At a blowup we retain the
chosen center on the target. At a chart we keep the open immersion. -/
def Projected {n : ℕ} : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → {P U : LocRingSpC} → Sequence P U →
      SheetPresentation n R P → SheetPresentation n T U → Set P.space → Prop
  | _,_,_,_,@Route.chart _ _ i _,P,U,t,α,β,I =>
    ∃ (φ : U ⟶ P) (h : LocallyRingedSpace.IsOpenImmersion φ.val),
      t = @Sequence.chart _ _ φ h ∧ SheetChart i φ α β I
  | _,_,_,_,@Route.blow _ _ _ _ b,P,U,t,α,β,_ =>
    ∃ (φ : U ⟶ P) (F : Set P.space) (v : Stage φ F),
      t = Sequence.blow v ∧ SheetBlow b φ α β F
  | _,_,_,_,@Route.comp _ T _ _ _ _ _ r s,P,U,t,α,γ,I =>
    ∃ (Q : LocRingSpC) (f : Sequence P Q) (g : Sequence Q U) (β : SheetPresentation n T Q),
      t = f.comp g ∧ Projected r f α β I ∧ Projected s g β γ (f.proj.val.base ⁻¹' I)

theorem SheetDescent.project (v : SheetDescent r φ α α₁ I) :
    ∃ t : Sequence P U, φ = t.proj ∧ Projected r t α α₁ I := by
  induction r generalizing P U with
  | chart i =>
    have c : SheetChart i φ α α₁ I := v
    let _ := c.immersion
    exact ⟨.chart φ,rfl,φ,c.immersion,rfl,c⟩
  | blow b =>
    obtain ⟨F,h⟩ := v
    exact ⟨.blow h.stage,rfl,φ,F,h.stage,rfl,h⟩
  | comp r s ih it =>
    obtain ⟨Q,f,g,β,rfl,v₀,v₁⟩ := v
    obtain ⟨x,rfl,u⟩ := ih v₀
    obtain ⟨y,rfl,t⟩ := it v₁
    exact ⟨x.comp y,rfl,Q,x,y,β,rfl,u,t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
