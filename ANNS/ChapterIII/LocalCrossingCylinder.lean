module

public import ANNS.ChapterIII.LocalCrossingHypersurface

/-! # ANNS III.2.71–72. Coordinate domains are reduced coordinate hyperplanes, including dimension zero -/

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

def cylinder (Ω : Opens (H m)) : Opens (H (m+1)) :=
  ⟨Slice.first m 1 ⁻¹' (Ω : Set (H m)),Ω.isOpen.preimage (Slice.first m 1).continuous⟩

theorem cut_cylinder (Ω : Opens (H m)) : cut (cylinder Ω) = Ω := by
  ext z
  change Slice.first m 1 (Slice.incl m 1 z) ∈ Ω ↔ z ∈ Ω
  rw [Slice.first_incl]

theorem axis_iff (O : Opens (H (m+1))) (z : O) :
    z ∈ selected (plane O) {Fin.natAdd m 0} ↔ Slice.last m 1 z.val = 0 := by
  constructor
  · rintro ⟨i,hi,he⟩
    rw [Finset.mem_singleton.mp hi] at he
    funext j
    rw [Subsingleton.elim j 0]
    exact he
  exact fun e => ⟨_,Finset.mem_singleton_self _,congrFun e 0⟩

theorem axis_range (O : Opens (H (m+1))) (z : O) :
    z ∈ range (embed (plane O) {Fin.natAdd m 0}).val.base ↔ Slice.last m 1 z.val = 0 := by
  rw [embed_range (coordinate_boundary O)]
  exact axis_iff O z

theorem axis_iso (O : Opens (H (m+1))) :
    Nonempty (model (cut O) ≅ unionSpace (plane O) {Fin.natAdd m 0}) := by
  let D := plane O
  let A : Finset (Fin (m+1)) := {Fin.natAdd m 0}
  let i := embed D A
  have h := coordinate_boundary O
  have hc := (defining D A).presentation
  obtain ⟨f,hf,eq⟩ := slice_chart (complex h A) (red h A) hc
    (u := 𝟙 (model O)) (iso_open (Iso.refl _)) (axis_range O)
  rw [Category.comp_id] at eq
  have hs : Function.Surjective f.val.base := by
    intro y
    let z : O := i.val.base y
    have hz := (axis_range O z).mp ⟨y,rfl⟩
    have hp : Slice.first m 1 z.val ∈ cut O := by
      change Slice.incl m 1 _ ∈ O
      rw [Slice.incl_first hz]
      exact z.property
    let p : cut O := ⟨_,hp⟩
    refine ⟨p,hc.closed.isEmbedding.injective ?_⟩
    have hb : i.val.base (f.val.base p) = (insertZero O).val.base p :=
      congrArg (fun u : model (cut O) ⟶ model O => u.val.base p) eq
    exact hb.trans (Subtype.ext ((insert_base O p).trans (Slice.incl_first hz)))
  obtain ⟨e,_⟩ := onto_iso f hs
  exact ⟨e⟩

theorem nc_domain (Ω : Opens (H m)) : NC (model Ω) := by
  obtain ⟨e⟩ := axis_iso (cylinder Ω)
  rw [cut_cylinder] at e
  exact (NC.iso e).mpr (nc_union (coordinate_boundary _) _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
