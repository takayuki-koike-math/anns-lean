module

public import ANNS.ChapterIII.LocalCrossingPatch

/-! # ANNS III.2.71–72. Resolution of a normal-crossing hypersurface in ambient dimension at most d+1 -/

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

theorem hypersurface_dimension (h : Hypersurface R W) (p : (vanishing R W).base) :
    ambient (vanishing R W).object p + 1 = ambient R p.val := by
  have hx := (support_vanishing h.2.1).le p.property
  have hd : ambient (vanishing R W).object p = inside R W p.val :=
    congrArg natDim (closed_germ W p)
  have hi := inside_le (example_2_31_i h.1) h.2.1 hx
  have hc := h.2.2 p.val hx
  unfold Codimension.atPoint at hc
  omega

theorem normal_bound (hn : Normal R W)
    (hd : ∀ x ∈ W, localDim R x ≤ ((d+1 : ℕ) : Dimension.Value)) :
    Desingularizes (vanishing R W).object d := by
  have k := example_2_31_i hn.1.1
  have a := Reduction.canonical k hn.1.2.1
  have b := hypersurface_nc hn
  apply b.bound a.2.1 a.2.2.1
  apply Charts.dimension_bound b a.2.1
  intro p
  have hx := hd p.val ((support_vanishing hn.1.2.1).le p.property)
  rw [← cast_ambient k] at hx
  have hl : ambient R p.val ≤ d+1 := by exact_mod_cast hx
  rw [← hypersurface_dimension hn.1 p] at hl
  rw [← cast_ambient a.2.1]
  exact_mod_cast (Nat.le_of_succ_le_succ hl)

theorem normal_2_72 (hn : Normal R W) (hd : dim R ≤ ((d+1 : ℕ) : Dimension.Value)) :
    Desingularizes (vanishing R W).object d :=
  normal_bound hn fun x _ => (local_le R x).trans hd

theorem normal_embedded (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hn : Normal R (range c.val.base))
    (hd : dim R ≤ ((d+1 : ℕ) : Dimension.Value)) :
    Desingularizes T d := by
  let J := vanishing R (range c.val.base)
  have h := Reduction.canonical (example_2_31_i hn.1.1) hn.1.2.1
  obtain ⟨e,_⟩ := closed_equiv h.2.1 h.2.2.1 k hr J.presentation hc
    (J.inclusion_range.trans (support_vanishing hn.1.2.1))
  exact (normal_2_72 hn hd).transport e k hr

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
