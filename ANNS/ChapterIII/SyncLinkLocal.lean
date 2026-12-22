module

public import ANNS.ChapterIII.SyncAllCuts
public import ANNS.ChapterIII.LocalBlowLocalLift

/-! # ANNS III.2.71–72. Finite local factorizations between two global cuts -/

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

theorem Square.relative_support (s : Square i q₀ π) (t : Square i q₀ σ) :
    s.lift.val.base ⁻¹' (π.val.base ⁻¹' Z) = t.lift.val.base ⁻¹' (σ.val.base ⁻¹' Z) := by
  ext x
  simp only [mem_preimage,s.point,t.point]

namespace AtCut

theorem local_steps (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (Windows.incl D₀ n).val.base) :
    ∃ (J : LocRingSpC) (q : J ⟶ G) (d : Square i q u.proj)
      (N : LocRingSpC) (p : N ⟶ J), Nonempty (Square i (p ≫ q) v.proj) ∧
      Steps p (d.lift.val.base ⁻¹' (u.proj.val.base ⁻¹' singular R))
        (Windows.interval D₀ atlas B₀ C₀ n).length := by
  have z := x.centers.modification
  obtain ⟨_,r,_,_,_⟩ := (Windows.beginning D₀ atlas B₀ n).initial
  obtain ⟨g,b⟩ := route_source r z.target z.targetReduced
  obtain ⟨f,k,t,e,w,m,a⟩ := (Windows.between D₀ atlas l n).route
  obtain ⟨J,q,⟨s⟩⟩ := inverse_image i (Windows.vertex D₀ atlas B₀ n).proj
  obtain ⟨d⟩ := (x.restrict h).symm.exchange s
  obtain ⟨N,p,⟨u₁⟩,c⟩ := m.steps w g b
    (s.full.le.trans (preimage_mono (h.trans (Windows.small D₀ n))))
  have j := s.compose u₁
  rw [e] at j
  refine ⟨J,q,d,N,p,(y.restrict h).symm.exchange j,?_⟩
  rw [Square.relative_support d s,← a,List.length_map,events_length]
  exact c

theorem lift (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v) (h : B₀ ≤ C₀) :
    ∃! f : v.obj ⟶ u.obj, f ≫ u.proj = v.proj := by
  have a := y.centers.modification
  apply lift_local x.centers.modification a.source a.sourceReduced a.dense
  intro z
  obtain ⟨n,hz⟩ := Windows.point D₀ (v.proj.val.base z)
  obtain ⟨J,q,d,N,p,⟨e⟩,_⟩ := x.local_steps y h
    (i := Windows.incl D₀ n) (n := n) Subset.rfl
  exact ⟨N,e.lift,p ≫ d.lift,e.immersion,e.above hz,by
    rw [Category.assoc,d.comm,e.comm,Category.assoc]⟩

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
