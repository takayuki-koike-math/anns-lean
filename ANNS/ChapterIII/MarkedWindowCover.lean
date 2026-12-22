module

public import ANNS.ChapterIII.MarkedWindowContact

/-! # ANNS III.2.71–72. Common charts lying inside the compact targets of the disjoint union. -/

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
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {κ : O₂ ⟶ O₁} {u₁ : O ⟶ O₂} {Z₃ : Set O₁.space} {G₂ : FiniteIdeal L}
attribute [local instance] LocalAxis.immersion
variable {c : LocalAxis A n ℱ}
attribute [local instance] Parallel.Family.open_enter Axes.immersion
variable {F₀ : Parallel.Family σ R} {u : σ → AxisWindow A n ℱ}

namespace Bridges

/-- Pairs of open embeddings commuting over a map and landing inside a target. -/
def overMap (π : T ⟶ R) (Y : Set T.space) : Bridges R T where
  part i j := LocallyRingedSpace.IsOpenImmersion i.val ∧
    LocallyRingedSpace.IsOpenImmersion j.val ∧ j ≫ π = i ∧ range j.val.base ⊆ Y
  first u := u.1
  second u := u.2.1
  restrict := by
    intro N P i j v q hq
    let _ := v.1
    let _ := v.2.1
    refine ⟨comp_open q i,comp_open q j,?_,?_⟩
    · rw [Category.assoc,v.2.2.1]
    rintro _ ⟨x,rfl⟩
    exact v.2.2.2 ⟨q.val.base x,rfl⟩

theorem over_target (π : T ⟶ R) (Y : Set T.space) (K : Set R.space) :
    (overMap π Y).MapsInto K Y := by
  intro O i j u x _
  exact u.2.2.2 ⟨x,rfl⟩

theorem over_base (π : T ⟶ R) (Y : Set T.space) (e : π.val.base ⁻¹' Z ⊆ X) :
    (overMap π Y).MapsInto Z X := by
  intro O i j u
  rw [← u.2.2.1]
  exact fun {x} hx => @e (j.val.base x) hx

end Bridges

namespace AxisWindow

theorem covers (u : σ → AxisWindow A n ℱ)
    (e : ∀ x ∈ K, ∃ i, x ∈ (u i).region) :
    (Bridges.overMap (family u).projection (targets u)).Covers K := by
  intro x hx
  obtain ⟨i,y,hy,rfl⟩ := e x hx
  let U : Opens (u i).axis.dom.space := ⟨interior (u i).target,isOpen_interior⟩
  let q := inclusion (u i).axis.dom U
  refine ⟨_,q ≫ (u i).axis.incl,q ≫ (family u).enter i,
    ⟨comp_open q (u i).axis.incl,comp_open q ((family u).enter i),?_,?_⟩,⟨y,hy⟩,rfl⟩
  · rw [Category.assoc,Parallel.Family.enter_projection]
    rfl
  rintro _ ⟨z,rfl⟩
  have h : q.val.base z ∈ (u i).target := interior_subset z.property
  exact mem_iUnion.mpr ⟨i,q.val.base z,h,rfl⟩

end AxisWindow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
