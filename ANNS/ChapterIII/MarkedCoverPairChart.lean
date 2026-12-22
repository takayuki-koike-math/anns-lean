module

public import ANNS.ChapterIII.MarkedCoverPairDefs

/-! # ANNS III.2.71–72. Overlap charts survive open restriction -/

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

theorem Synced.chart (d : Synced (A := A) Γ p₀)
    [LocallyRingedSpace.IsOpenImmersion α.val]
    (g : (A.pull α).carrierSpace ⟶ A.carrierSpace)
    (k : g ≫ A.embed = (A.pull α).embed ≫ α) :
    Synced (A := A.pull α) (Γ.carry α) (g ≫ p₀) := by
  intro x y hx hy
  have l := map_comp _ _ k x
  have t := map_comp _ _ k y
  rw [A.locus_pull] at hy
  have hx' : A.embed.val.base (g.val.base x) ∈ locus A.ideal 2 := by rw [l]; exact hy
  obtain ⟨N,i,j,hi,hj,m,w,z,u,v⟩ := d (g.val.base x) (g.val.base y) hx hx'
  let U := pre i (imageOpen α ⊤) ⊓ pre j (imageOpen α ⊤)
  let q := inclusion N U
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ i).val := comp_open q i
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ j).val := comp_open q j
  obtain ⟨a,ha,e⟩ := sub_open (q ≫ i) α (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨r,_,e⟩ := x.property.1
    exact ⟨r,e⟩)
  obtain ⟨b,hb,f⟩ := sub_open (q ≫ j) α (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨r,_,e⟩ := x.property.2
    exact ⟨r,e⟩)
  let z' : (N.restrict U).space :=
    ⟨z,⟨_,trivial,(u.trans l).symm⟩,⟨_,trivial,(v.trans t).symm⟩⟩
  refine ⟨_,a,b,ha,hb,?_,?_,z',?_,?_⟩
  · change Γ.relates (a ≫ α) (b ≫ α)
    rw [e,f]
    exact Γ.precomp m q
  · intro r x' y' h k'
    apply w (q.val.base r) (g.val.base x') (g.val.base y')
    · exact (map_comp _ _ e r).symm.trans
        ((congrArg α.val.base h).trans (map_comp _ _ k x').symm)
    · exact (map_comp _ _ f r).symm.trans
        ((congrArg α.val.base k').trans (map_comp _ _ k y').symm)
  · exact (embedding α).injective ((map_comp _ _ e z').trans (u.trans l))
  · exact (embedding α).injective ((map_comp _ _ f z').trans (v.trans t))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
