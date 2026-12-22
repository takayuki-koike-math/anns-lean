module

public import ANNS.ChapterIII.LocalCrossingSquare

/-! # ANNS III.2.71–72. An open restriction with exactly the labels through a specified point -/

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

variable {u : T ⟶ R} {v : L ⟶ T}

theorem selected_inverse (u : T ⟶ R) (D : ι → Set R.space) (A : Finset ι) :
    selected (Monomial.inverse u D) A = u.val.base ⁻¹' selected D A := rfl

theorem omit_absent (h : Boundary D) (x : R.space) (A : Finset ι) :
    ∃ V : Opens R.space, x ∈ V ∧
      selected (Monomial.inverse (inclusion R V) D) (here D A x) =
        (inclusion R V).val.base ⁻¹' selected D A := by
  let B := A \ here D A x
  let V : Opens R.space := ⟨(selected D B)ᶜ,
    (analytic_closed (h.hypersurface B).2.1).isOpen_compl⟩
  refine ⟨V,?_,?_⟩
  · rintro ⟨i,hi,hx⟩
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
    exact hb (mem_here.mpr ⟨ha,hx⟩)
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    exact ⟨i,(mem_here.mp hi).1,hz⟩
  rintro ⟨i,hi,hz⟩
  have he : i ∈ here D A x := by
    by_contra hn
    exact (show V from z).property ⟨i,Finset.mem_sdiff.mpr ⟨hi,hn⟩,hz⟩
  exact ⟨i,he,hz⟩

theorem open_union [Fintype ι] (h : Boundary D)
    (u : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion u.val]
    (he : selected (Monomial.inverse u D) B = u.val.base ⁻¹' selected D A) :
    Nonempty (IdentityGluing.Square u (embed (Monomial.inverse u D) B) (embed D A)) := by
  have k := h.restrict u
  apply reduced_square (complex h A) (red h A) (complex k B) (red k B)
    (defining D A).presentation (defining _ B).presentation u
  rw [embed_range k,embed_range h]
  exact he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
