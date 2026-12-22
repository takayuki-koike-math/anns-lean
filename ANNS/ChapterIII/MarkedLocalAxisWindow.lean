module

public import ANNS.ChapterIII.MarkedLocalAxisBlow

/-! # ANNS III.2.71–72. A finite system of compact chart targets around the marked cosupport. -/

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

/-- A contact chart and a compact set in its domain. The interiors will be
used to define the comparisons, the compact sets as the targets of resolution. -/
structure AxisWindow (A : FiniteIdeal R) (n : ℕ) (F : ι → Set R.space) where
  axis : LocalAxis A n F
  target : Set axis.dom.space
  compact : IsCompact target

def AxisWindow.region (u : AxisWindow A n ℱ) : Set R.space :=
  u.axis.incl.val.base '' interior u.target

theorem AxisWindow.open_region (u : AxisWindow A n ℱ) : IsOpen u.region :=
  u.axis.immersion.base_open.isOpenMap _ isOpen_interior

theorem AxesNear.window (w : AxesNear A n ℱ) (hx : x ∈ locus A.ideal (n+1)) :
    ∃ u : AxisWindow A n ℱ, x ∈ u.region := by
  obtain ⟨t,y,rfl⟩ := w _ hx
  let _ := remark_2_30 (example_2_31_i t.smooth)
  obtain ⟨C,hC,f⟩ := exists_compact_mem_nhds (show t.dom.space from y)
  exact ⟨⟨t,C,hC⟩,y,mem_interior_iff_mem_nhds.mpr f,rfl⟩

theorem AxesNear.finite (w : AxesNear A n ℱ) (h : IsComplexManifold R) (hc : IsCompact K) :
    ∃ (σ : Type) (_ : Fintype σ) (v : σ → AxisWindow A n ℱ),
      ∀ x ∈ locus A.ideal (n+1) ∩ K, ∃ i, x ∈ (v i).region := by
  let C := locus A.ideal (n+1) ∩ K
  have p : IsCompact C := by
    rw [show C = K ∩ locus A.ideal (n+1) from inter_comm _ _]
    exact hc.inter_right (analytic_closed (analytic_locus h A.finite _))
  choose u hu using fun x : C => w.window x.property.1
  obtain ⟨s,hs⟩ := p.elim_finite_subcover (fun i => (u i).region)
    (fun i => (u i).open_region) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  refine ⟨↥s,inferInstance,fun i => u i.val,?_⟩
  intro x hx
  obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨i,hi⟩,e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
