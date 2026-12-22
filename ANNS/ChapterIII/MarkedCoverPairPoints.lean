module

public import ANNS.ChapterIII.MarkedCoverPairCarrier

/-! # ANNS III.2.71–72. Matching a marked point on both sides of the lifted overlap -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
open Reduction
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {c : T ⟶ R} {P₀ : Set T.space}
open Monomial.Separation
variable {q₁ : S ⟶ L} {θ : O ⟶ O₁} {y₁ y₂ : T.space} {z₁ z₂ : S.space}
    {o : L.space}
variable {p₀ : A.carrierSpace ⟶ T} {x₁ x₂ : A.carrierSpace.space}
    {p₃ : G.carrierSpace ⟶ L} {g₁ : G.carrierSpace ⟶ A.carrierSpace}
    {π₁ : S ⟶ R} {l₁ : L ⟶ T}
    {u₁ u₂ : G.carrierSpace.space} {s₃ s₄ : O ⟶ R}
variable {η₁ : O₁ ⟶ O}

theorem Tracks.blow (w : Tracks (A := A) p₀ s₃ s₄)
    (e : g₁ ≫ A.embed = G.embed ≫ π₁)
    (v : OpenSheets.Lift p₀ l₁ g₁ Y p₃)
    (s : Square s₃ η₁ π₁) (t : Square s₄ η₁ π₁)
    (hL : IsComplexManifold S)
    (a : s.lift.val.base ⁻¹' G.ideal.support = t.lift.val.base ⁻¹' G.ideal.support) :
    Tracks (A := G) p₃ s.lift t.lift := by
  apply Tracks.upstairs v hL a
  intro r x y hx hy
  exact w (η₁.val.base r) (g₁.val.base x) (g₁.val.base y)
    ((s.point r).symm.trans ((congrArg π₁.val.base hx).trans (map_comp _ _ e x).symm))
    ((t.point r).symm.trans ((congrArg π₁.val.base hy).trans (map_comp _ _ e y).symm))

theorem matched_above [LocallyRingedSpace.IsOpenImmersion s₃.val]
    (e : g₁ ≫ A.embed = G.embed ≫ π₁)
    (v : OpenSheets.Lift p₀ l₁ g₁ Y p₃)
    (s : Square s₃ η₁ π₁) (t : Square s₄ η₁ π₁)
    (a : s.lift.val.base ⁻¹' G.ideal.support = t.lift.val.base ⁻¹' G.ideal.support)
    (w : Tracks (A := G) p₃ s.lift t.lift) (u : O.space)
    (x : s₃.val.base u = A.embed.val.base (g₁.val.base u₁))
    (y : s₄.val.base u = A.embed.val.base (g₁.val.base u₂))
    (h : p₃.val.base u₁ = p₃.val.base u₂) :
    ∃ z, s.lift.val.base z = G.embed.val.base u₁ ∧ t.lift.val.base z = G.embed.val.base u₂ := by
  obtain ⟨z,hz⟩ := s.above (x := G.embed.val.base u₁) ⟨u,x.trans (map_comp _ _ e u₁)⟩
  have l : η₁.val.base z = u :=
    (embedding s₃).injective ((s.point z).symm.trans
      ((congrArg π₁.val.base hz).trans ((map_comp _ _ e u₁).symm.trans x.symm)))
  have b : z ∈ t.lift.val.base ⁻¹' G.ideal.support := by
    rw [← a,mem_preimage,hz]
    exact G.embed_range.le ⟨_,rfl⟩
  obtain ⟨z',hz'⟩ := G.embed_range.ge b
  have r : z' = u₂ := by
    apply v.unique _ ((w z u₁ z' hz hz'.symm).symm.trans h)
    apply A.embed_inj
    exact (map_comp _ _ e z').trans ((congrArg π₁.val.base hz').trans
      ((t.point z).trans ((congrArg s₄.val.base l).trans y)))
  exact ⟨z,hz,hz'.symm.trans (congrArg G.embed.val.base r)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
