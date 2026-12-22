module

public import ANNS.ChapterIII.LocalCrossingExtra

/-! # ANNS III.2.71–72. Uniformizing the number of labels by unused slots -/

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

theorem Piece.more (hx : x ∈ a.region) :
    ∃ b : Piece E, x ∈ b.region ∧ b.parts.card = a.parts.card+1 := by
  let F := extra a.walls
  let B := enlarged a.parts
  have k : Boundary F := extra_boundary a.good
  obtain ⟨e,eq,_⟩ := equiv_union (complex k B) (red k B) (defining F B).presentation
    a.good ((embed_range k B).trans (extra_union a.walls a.parts))
  let _ := iso_open e
  let s := a.side.trans (oldIndex a.idx)
  have hs (j : σ) : s j ∉ B :=
    fun hj => a.apart j (some_carried.mp ((Finset.mem_insert.mp hj).resolve_left nofun))
  have hm (j : σ) : (e.hom ≫ a.enter).val.base ⁻¹' E j =
      (embed F B).val.base ⁻¹' F (s j) := by
    change e.hom.val.base ⁻¹' (a.enter.val.base ⁻¹' E j) = _
    rw [a.marks]
    ext z
    have he : (embed a.walls a.parts).val.base (e.hom.val.base z) = (embed F B).val.base z :=
      congrArg (fun u : unionSpace F B ⟶ a.ambient => u.val.base z) eq
    exact Iff.of_eq (congrArg (fun y => y ∈ a.walls (a.side j)) he)
  let b : Piece E := ⟨a.ambient,Option a.idx,inferInstance,F,k,B,s,hs,e.hom ≫ a.enter,comp_open _ _,hm⟩
  obtain ⟨p,rfl⟩ := hx
  exact ⟨b,⟨e.inv.val.base p,congrArg a.enter.val.base
    (congrArg (fun u : a.obj ⟶ a.obj => u.val.base p) e.inv_hom_id)⟩,enlarged_size _⟩

theorem Piece.size (hx : x ∈ a.region) (hl : a.parts.card ≤ n) :
    ∃ b : Piece E, x ∈ b.region ∧ b.parts.card = n := by
  induction n,hl using Nat.le_induction with
  | base => exact ⟨a,hx,rfl⟩
  | succ k _ ih =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨t,ht,hu⟩ := b.more hb
    exact ⟨t,ht,hu.trans (congrArg Nat.succ he)⟩

theorem Charts.size (g : Charts E) (h : IsComplexSpace R) (b : Bounded R n) (x : R.space) :
    ∃ a : Piece E, x ∈ a.region ∧ a.parts.card = n := by
  obtain ⟨a,hx,e⟩ := g.center h x
  exact a.size hx (e.trans_le (b x))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
