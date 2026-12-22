module

public import ANNS.ChapterIII.MarkedOverContactAligned

/-! # ANNS III.2.71–72. Equivariant resolution on a space carrying one contact equation and descent to the base. -/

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
variable {ht : IsComplexManifold T} {X₁ : Set T.space} {𝒢 : ι → Set T.space}

theorem Contact.matching_step [Fintype ι] (t : Contact h A n M)
    (b : Boundary (augmented M.ideal.support ℱ))
    (w : EquivariantMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    EquivariantResolution
      (Comparisons.matching (A.homogenize h n) (augmented M.ideal.support ℱ))
      (M.ideal.support ∪ selected ℱ Finset.univ) (A.homogenize h n) (n+1) K := by
  let P := A.homogenize h n
  let F := augmented M.ideal.support ℱ
  let Δ := Comparisons.matching P F
  have l : Δ.Labels F := Comparisons.labels_matching P F
  have f : Δ.Fixed M.ideal.support := l none
  have m : Δ.Keeps M := Comparisons.Keeps.of_support f h t.toSimpleEquation
  exact t.homogenized.contact.invariant_step b w hd hc
    (Comparisons.generated_matching P F) m (Comparisons.keeps_matching P F)
    (fun i => l (some i))

theorem Contact.over_step [Fintype ι] (t : Contact ht (A.pull π) n D)
    (b : Boundary (augmented D.ideal.support (inverse π ℱ)))
    (w : EquivariantMaximal d) (hd : ∀ x, localDim T x ≤ ↑(d+1)) (hc : IsCompact Y)
    (h : IsComplexManifold R) (g : Γ.Generated) (a : Γ.Keeps A) (l : Γ.Labels ℱ)
    (c : (Bridges.overMap π Y).Covers (locus A.ideal (n+1) ∩ K)) :
    EquivariantResolution Γ (selected ℱ Finset.univ) A (n+1) K := by
  have z : Labelled T (D.ideal.support ∪ selected (inverse π ℱ) Finset.univ) :=
    ⟨_,inferInstance,_,b,selected_augmented _ _⟩
  refine (Bridges.over_aligned t b a l Y).resolve h z g a c (Bridges.over_base π Y ?_)
    (Bridges.over_target π Y K) (t.matching_step b w hd hc)
  rw [selected_inverse]
  exact subset_union_right

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
