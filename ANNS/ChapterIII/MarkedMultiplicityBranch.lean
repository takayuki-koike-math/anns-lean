module

public import ANNS.ChapterIII.MarkedEquivariantResidual
public import ANNS.ChapterIII.MarkedThresholdExponent
public import ANNS.ChapterIII.MonomialInteriorSupport

/-! # ANNS III.2.71–72. Matching individual branches in two normal crossing labellings. -/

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
variable {Γ₀ : Comparisons S}
variable {𝒟 : σ → Set R.space} {α : Type} {𝒜 : α → Set R.space}
attribute [local instance] Axes.immersion
open Threshold

/-- A local smooth branch of one labelling matches a branch of another
labelling as soon as the first support is contained in the second. -/
theorem branch_match [Fintype ι] [Fintype σ] (b : Boundary ℱ) (d : Boundary 𝒟)
    (e : selected ℱ Finset.univ ⊆ selected 𝒟 Finset.univ) (i : through ℱ x) :
    ∃ j : through 𝒟 x, ∀ᶠ y in 𝓝 x, y ∈ ℱ i.val ↔ y ∈ 𝒟 j.val := by
  obtain ⟨a⟩ := d.charts x
  let p : Finset (Fin a.dim) := Finset.univ.image (a.slot : through 𝒟 x → Fin a.dim)
  have v : ∀ᶠ q in 𝓝 a.p, a.map.val.base q ∈ ℱ i.val →
      ∃ t ∈ p, q.val t = a.p.val t := by
    apply Eventually.of_forall
    intro q hq
    obtain ⟨j,_,hj⟩ := e ⟨i.val,Finset.mem_univ _,hq⟩
    obtain ⟨w,h⟩ := (a.plane j q).mp hj
    exact ⟨_,Finset.mem_image.mpr ⟨⟨j,w⟩,Finset.mem_univ _,rfl⟩,
      h.trans (congrFun a.zero _).symm⟩
  obtain ⟨t,ht,f⟩ := hypersurface_slot b.manifold (b.one i.val).1 (b.one i.val).2
    (a.here.symm ▸ i.property) v
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  refine ⟨j,?_⟩
  have hh : Filter.map a.map.val.base (𝓝 (show (model a.dom).space from a.p)) = 𝓝 x :=
    (a.immersion.base_open.map_nhds_eq a.p).trans (congrArg nhds a.here)
  rw [← hh,eventually_map]
  filter_upwards [f] with q h
  rw [h,a.on j.property q,a.zero]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
