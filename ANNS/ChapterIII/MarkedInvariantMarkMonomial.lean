module

public import ANNS.ChapterIII.MarkedMultiplicityInvariant
public import ANNS.ChapterIII.MarkedAdaptedMonomial

/-! # ANNS III.2.71–72. The monomial schedule uses invariant centers. -/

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
variable {u : ι → ℕ} {E₀ : Faces ι}

theorem Comparisons.Labels.stratum (v : Γ.Labels ℱ) (C : Finset ι) :
    Γ.Fixed (Monomial.stratum ℱ C) := by
  intro S i j _ _ a
  ext y
  exact forall_congr' fun t => forall_congr' fun _ => Set.ext_iff.mp (v t a) y

namespace Threshold

theorem Schedule.equivariant (hm : 0 < m) (s : Threshold.Schedule E₀ u m k) :
    ∀ [Fintype ι] {R : LocRingSpC} {D : ι → Set R.space} {Γ : Comparisons R},
      faces D ⊆ E₀ → ∀ h : Boundary D, Γ.Generated → Γ.Labels D →
        EquivariantResolution Γ (selected D Finset.univ) (single h u) m univ := by
  induction s with
  | finish a =>
    intro _ R D Γ e h _ _
    apply EquivariantResolution.finish
    rw [Threshold.empty h e a]
    exact empty_subset _
  | @step ι E u m k C c _ _ ih =>
    intro _ R D Γ e h p v
    have hc := c.nonempty hm
    obtain ⟨T,π,b,h',z⟩ := h.next hc
    have t : Γ.Fixed (Monomial.stratum D C) := v.stratum C
    apply EquivariantResolution.blow b (along h hc c.weight) (h.respects_stratum hc) t
    rw [transform h hc b c.weight,preimage_univ,← h.selected_after,after_stratum]
    refine ih hm (z.subset e) h' (p.blow h.manifold b t) ?_
    rw [← after_stratum]
    exact v.after_blow p b t

theorem invariant_monomial [Fintype ι] (h : Boundary ℱ) (u : ι → ℕ) (hm : 0 < m)
    (v : Z ⊆ selected ℱ Finset.univ) (p : Γ.Generated) (e : Γ.Labels ℱ) :
    EquivariantResolution Γ Z (single h u) m K := by
  obtain ⟨k,s⟩ := Threshold.schedule (faces ℱ) u hm
  exact (s.equivariant hm (Subset.refl _) h p e).mono (subset_univ K) v

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
