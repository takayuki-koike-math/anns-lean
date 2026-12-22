module

public import ANNS.ChapterIII.SyncStageSkip

/-! # ANNS III.2.71–72. Every intermediate stage of matched principalizations agrees -/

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
variable {σ : L ⟶ R} {q₁ : J ⟶ G} {D₁ : Set T.space} {E₁ : Set L.space}
variable {a₀ : Event R} {b₀ : Event S} {a₁ : Event T} {b₁ : Event L}
    {α : List (Event R)} {β : List (Event S)} {γ : List (Event T)} {δ : List (Event L)}

theorem Together.stagewise (v : Together a r s) (x : Retains r K) (y : Retains s E)
    (f : w.FitsIn K E) (p : a.relates w.left w.right) : Stagewise w r s := by
  induction v with
  | apart v u => exact stagewise_apart v u x y f p
  | @apartRev _ _ _ _ _ _ _ _ a _ _ u v =>
    exact (stagewise_apart (a := a.flip) u v y x f.flip p).flip
  | blow b c v => exact Stagewise.blow b c (v p)
  | comp a _ ih it =>
    obtain ⟨d⟩ := a.shared x.1 y.1 f p
    exact (ih x.1 y.1 f p).comp d (it x.2 y.2 (d.fits f) (d.carry p))
  | first v _ ih =>
    obtain ⟨d⟩ := v.shared x.1 (w := w) f.1 p
    exact Stagewise.first (v.hidden x.1 f.1 p) d (ih x.2 y (f.left d) (d.carry_left p))
  | second v _ ih =>
    obtain ⟨d⟩ := v.shared_right y.1 (w := w) f.2 p
    exact Stagewise.second (v.hidden y.1 (w := w.flip) f.2 p) d
      (ih x y.2 (f.right d) (d.carry_right p))

theorem PrincipalRun.stagewise (v : PrincipalRun h A K r) (u : PrincipalRun h₁ B E s)
    (f : w.FitsIn K E) (t : A.pull w.left = B.pull w.right) :
    Stagewise w r s := by
  have a := marked_compare v.run u.run (by decide) (sameIdeal.both A B)
    (sameIdeal.keeps _ _) .nil
  exact a.stagewise v.history.retains u.history.retains f (sameIdeal.relates t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
