module

public import ANNS.ChapterIII.SyncLinkSquare
public import ANNS.ChapterIII.LocalBlowTailIso

/-! # ANNS III.2.71–72. The transition between two cuts is locally a finite sequence of blowups -/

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
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}

namespace AtCut

theorem modification (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (h : B₀ ≤ C₀) : Over (x.arrow y h) (u.proj.val.base ⁻¹' singular R) :=
  over_factor x.centers.modification y.centers.modification (comm h)

theorem on_interval (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v) (l : B₀ ≤ C₀)
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (Windows.incl D₀ n).val.base) :
    ∃ (J : LocRingSpC) (q : J ⟶ G) (d : Square i q u.proj)
      (N : LocRingSpC) (p : N ⟶ J), Nonempty (Square d.lift p (x.arrow y l)) ∧
      Nonempty (Square i (p ≫ q) v.proj) ∧
      Steps p (d.lift.val.base ⁻¹' (u.proj.val.base ⁻¹' singular R))
        (Windows.interval D₀ atlas B₀ C₀ n).length := by
  obtain ⟨J,q,d,N,p,⟨e⟩,s⟩ := x.local_steps y l h
  exact ⟨J,q,d,N,p,⟨(x.full_square y l d e).choose⟩,⟨e⟩,s⟩

theorem near (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) {H : Set u.obj.space} (k : IsCompact H) :
    FiniteNear (x.arrow y l) (u.proj.val.base ⁻¹' singular R) H := by
  obtain ⟨n,e⟩ := Windows.cover D₀ (k.image u.proj.val.base.hom.continuous)
  obtain ⟨J,q,d,N,p,b,_,s⟩ := x.on_interval y l
    (i := Windows.incl D₀ n) (n := n) Subset.rfl
  exact ⟨J,d.lift,N,p,_,d.immersion,fun z hz => d.above (e ⟨z,hz,rfl⟩),b,s⟩

theorem factors (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) : ModificationByCenters (x.arrow y l) (u.proj.val.base ⁻¹' singular R) :=
  ⟨x.modification y l,of_near (x.modification y l)
    (smooth_preimage x.centers.modification (singular_smooth_off R))
    (fun _ => x.near y l)⟩

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
