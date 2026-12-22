module

public import ANNS.ChapterIII.BlowupGeneratorsGlobal

/-! # ANNS III.2.71–72. Local existence for every locally finitely generated ideal with dense unit locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open Coordinates ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

theorem generated_on (i : T ⟶ R) (hi : ∀ p, i.val.base p ∈ U)
    (s : Fin m → Sections R.space U)
    (hs : ∀ y (hy : y ∈ U), I.atPoint y = generatedAt (R := R) s hy) :
    Generated (extendIdeal i I) := by
  have h : ⊤ ≤ Pullback.pre i U := fun p _ => hi p
  refine ⟨m,fun j => Pullback.read i h (s j),?_⟩
  intro y
  rw [extended_stalk,hs _ (hi y),generatedAt,Ideal.map_span,← range_comp]
  congr 2
  funext j
  exact (germ_read (φ := i) h (s j) (show y ∈ (⊤ : Opens T.space) from trivial)).symm

theorem local_existence (h : IsComplexSpace R) (hr : Reduced R)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ Generated (extendIdeal (inclusion R U) I) ∧
      Admits (extendIdeal (inclusion R U) I) := by
  obtain ⟨U,hx,m,s,hs⟩ := I.finite_iff.mp hi x
  let i := inclusion R U
  have hg := generated_on i (fun p => p.property) s hs
  refine ⟨U,hx,hg,hg.admits (space_out i h) (ReducedFunctions.reduced_open i hr) ?_⟩
  rw [extend_support]
  exact dense_open i hd

theorem local_center (h : IsComplexSpace R) (hr : Reduced R)
    (Z : Set R.space) (hz : AnalyticSubset R Z) (hd : Dense Zᶜ) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧
      ∃ (S : LocRingSpC) (π : S ⟶ R.restrict U),
        Over π ((inclusion R U).val.base ⁻¹' Z) ∧
        BlowsUp (vanishing (R.restrict U) ((inclusion R U).val.base ⁻¹' Z)) π := by
  obtain ⟨U,hx,_,ha⟩ := local_existence h hr (finite_vanishing h hz)
    (by rw [support_vanishing hz]; exact hd) x
  rw [IdentityGluing.vanishing_pull] at ha
  obtain ⟨S,π,a,d⟩ := ha
  rw [support_vanishing (analytic_preimage hz _)] at a
  exact ⟨U,hx,S,π,a,d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
