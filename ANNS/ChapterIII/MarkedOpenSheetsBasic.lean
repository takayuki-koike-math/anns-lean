module

public import ANNS.ChapterIII.MarkedHypersurfaceDropResolution

/-! # ANNS III.2.71–72. Open local charts and pullback of reduced defining ideals. -/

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

/-- A local isomorphism of possibly singular complex spaces. Surjectivity is
required only separately on the locus under consideration. -/
def OpenSheets (f : T ⟶ R) : Prop :=
  ∀ y : T.space, ∃ (S : LocRingSpC) (i : S ⟶ T),
    LocallyRingedSpace.IsOpenImmersion i.val ∧
    LocallyRingedSpace.IsOpenImmersion (i ≫ f).val ∧ y ∈ range i.val.base

namespace OpenSheets

theorem of_open (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] :
    OpenSheets π := by
  intro y
  let _ := iso_open (Iso.refl T)
  exact ⟨_,𝟙 _,iso_open (Iso.refl T),by rw [Category.id_comp]; infer_instance,y,rfl⟩

theorem isOpenMap (w : OpenSheets π) : IsOpenMap π.val.base := by
  intro V hv
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨S,i,hi,hj,z,rfl⟩ := w y
  refine ⟨(i ≫ π).val.base '' (i.val.base ⁻¹' V),?_,
    hj.base_open.isOpenMap _ (hv.preimage i.val.base.hom.continuous),z,hy,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨i.val.base x,hx,rfl⟩

theorem dense (w : OpenSheets π) (d : Dense Z) : Dense (π.val.base ⁻¹' Z) :=
  d.preimage w.isOpenMap

theorem ideal (w : OpenSheets π) (Z : Set R.space) :
    extendIdeal π (vanishing R Z) = vanishing T (π.val.base ⁻¹' Z) := by
  apply DefiningIdeal.ext_stalk
  intro y
  obtain ⟨S,i,hi,hj,z,rfl⟩ := w y
  have e : extendIdeal i (extendIdeal π (vanishing R Z)) =
      extendIdeal i (vanishing T (π.val.base ⁻¹' Z)) := by
    rw [← extend_comp,IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull]
    rfl
  have t := congrArg (fun J : DefiningIdeal S => J.atPoint z) e
  dsimp only at t
  rw [extended_stalk i,extended_stalk i] at t
  exact (Function.LeftInverse.injective (g := Ideal.comap (Pullback.sharp i z))
    (fun J => J.comap_map_of_bijective _ (openStalk i z).bijective)) t

end OpenSheets

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
