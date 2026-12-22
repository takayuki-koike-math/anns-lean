module

public import ANNS.ChapterIII.SyncChartCover

/-! # ANNS III.2.71–72. Descent of equal centers from distinct auxiliary spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}

theorem ChartLink.centers (v : ChartLink ℬ ℭ A n a b)
    (h : IsComplexManifold R) (u : a.Keeps A B)
    (c : ℬ.Covers (locus A.ideal (n+1))) (d : ℭ.Covers (locus B.ideal (n+1)))
    (m : CenterOn ℬ A n Z F) (l : CenterOn ℭ B n W H) (e : b.Fixed F H) :
    a.Fixed Z W := by
  intro G i j hi hj w
  ext x
  have eq : i.val.base x ∈ locus A.ideal (n+1) ↔ j.val.base x ∈ locus B.ideal (n+1) :=
    Set.ext_iff.mp (u.order (n+1) w) x
  by_cases t : i.val.base x ∈ locus A.ideal (n+1)
  · obtain ⟨J,q,f,g,r,s,y,rfl⟩ := both_at (i := i) (j := j) (x := x) c d t (eq.mp t)
    let _ := ℬ.first r
    let _ := ℬ.second r
    let _ := ℭ.second s
    have z := v r s (a.precomp w q) (OpenRestriction.manifold (q ≫ i) h)
    have p : y ∈ locus (A.pull (q ≫ i)).ideal (n+1) := by
      rw [FiniteIdeal.locus_pull]
      exact t
    change y ∈ (q ≫ i).val.base ⁻¹' Z ↔ y ∈ (q ≫ j).val.base ⁻¹' W
    rw [m.match_on r,l.match_on s]
    exact z.centers e p
  exact iff_of_false (fun z => t (m.subset z)) (fun z => t (eq.mpr (l.subset z)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
