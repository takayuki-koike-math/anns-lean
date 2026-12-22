module

public import ANNS.ChapterIII.LocalCrossingNear

/-! # ANNS III.2.71–72. Bounds and compactness required only on singular points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

open Dimension
open scoped ENat

theorem resolve_near_compact (h : IsComplexSpace R) (hr : Reduced R) {K : Set R.space}
    (g : ∀ x ∈ K ∩ singular R, LocalPresentation R x)
    (hc : IsCompact (K ∩ singular R)) :
    ∃ (V : Opens R.space) (n : ℕ), K ⊆ V ∧ Desingularizes (R.restrict V) n := by
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun a : Piece (noMarks R) => a.region)
    (fun a => a.open_region) (fun x hx => mem_iUnion.mpr (piece_of_presentation h hr (g x hx)))
  let n := s.sup fun a => a.parts.card
  have hb (x) (hx : x ∈ K ∩ singular R) : Depth.count R x ≤ n+1 := by
    obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (hs hx)
    exact le_trans ((a.bound h he).trans
      (Finset.le_sup (f := fun a : Piece (noMarks R) => a.parts.card) ha)) (Nat.le_succ _)
  obtain ⟨V,hV,b⟩ := resolve_near h hr g hb
  exact ⟨V,n,hV,b⟩

theorem compact_near (h : IsComplexSpace R) (hr : Reduced R) {K : Set R.space}
    (hc : IsCompact K) (g : ∀ x ∈ K ∩ singular R, LocalPresentation R x) :
    ∃ (V : Opens R.space) (n : ℕ), K ⊆ V ∧ Desingularizes (R.restrict V) n :=
  resolve_near_compact h hr g (hc.inter_right (analytic_closed (SingularLocus.analytic h)))

theorem singular_bound (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x)
    (b : ∀ x ∈ singular R, Depth.count R x ≤ n+1) : Desingularizes R n := by
  obtain ⟨V,hV,a⟩ := resolve_near h hr (K := singular R)
    (fun x hx => g x hx.1) (fun x hx => b x hx.1)
  exact a.extend (inclusion R V) h hr (by rwa [OpenLift.incl_range])

theorem singular_dimension (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x)
    (b : ∀ x ∈ singular R, localDim R x ≤ n) : Desingularizes R n := by
  apply singular_bound h hr g
  intro x hx
  have ht := b x hx
  rw [← cast_ambient h x] at ht
  have he : ambient R x ≤ n := by exact_mod_cast ht
  exact (Charts.local_bound ((singular_iff h hr).mpr g) h x).trans (Nat.succ_le_succ he)

theorem singular_compact (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x)
    (hc : IsCompact (singular R)) : FiniteResolution R :=
  ((singular_iff h hr).mpr g).compact h hr hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
