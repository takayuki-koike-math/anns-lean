module

public import ANNS.ChapterIII.SeparationWindow

/-! # ANNS III.2.71–72. The inclusion of a coordinate slice as a morphism of complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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

variable (O : Opens (H (m+r)))

def cut : Opens (H m) :=
  ⟨Slice.incl m r ⁻¹' (O : Set (H (m+r))),O.isOpen.preimage (Slice.incl m r).continuous⟩

def extension : Fin (m+r) → Sections (model (cut O)).space ⊤ :=
  Fin.append (fun i => coord (cut O) i) (fun _ : Fin r => 0)

theorem extension_value (z : cut O) :
    tuple (R := model (cut O)) (extension O) z = Slice.incl m r z.val := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [tuple,extension,Fin.append_left,Slice.incl_apply,Fin.append_left]
    exact coord_value z i
  intro i
  rw [tuple,extension,Fin.append_right,Slice.incl_apply,Fin.append_right,map_zero,map_zero]
  rfl

def insertZero : model (cut O) ⟶ model O :=
  toModel (domain (cut O)).modeled (extension O) fun z => by
    rw [extension_value]
    exact (show cut O from z).property

theorem insert_coord (i : Fin (m+r)) :
    pull (insertZero O) (coord O i) = extension O i :=
  toModel_pull _ _ _ _

theorem insert_base (z : cut O) :
    (show O from (insertZero O).val.base z).val = Slice.incl m r z.val := by
  rw [← extension_value]
  funext j
  rw [base_coord,insert_coord]
  rfl

theorem insert_injective : Function.Injective (insertZero O).val.base := by
  intro p q he
  apply Subtype.ext
  apply Slice.injective m r
  exact (insert_base O p).symm.trans
    ((congrArg (fun v : O => v.val) he).trans (insert_base O q))

theorem insert_last (z : cut O) :
    Slice.last m r (show O from (insertZero O).val.base z).val = 0 := by
  rw [insert_base,Slice.last_incl]

theorem insert_first (z : cut O) (k : Fin m) :
    (show O from (insertZero O).val.base z).val (k.castAdd r) = z.val k := by
  rw [insert_base,Slice.incl_apply,Fin.append_left]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
