module

public import ANNS.ChapterIII.MarkedControl

/-! # ANNS III.2.71–72. Controlled transforms commute with restriction and disappear at resolved directions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

variable (a : LocallyFinitelyGenerated I.asModule) (b : Stage π Z)

variable {i : L ⟶ R} {q : S ⟶ L}

theorem exceptional_square [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i q π) :
    extendIdeal D.lift (exceptional π Z) = exceptional q (i.val.base ⁻¹' Z) := by
  rw [exceptional,D.ideal,IdentityGluing.vanishing_pull,exceptional]

include a b

theorem AlongCenter.square (e : AlongCenter I Z n)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i q π) :
    extendIdeal D.lift (control π Z I n) =
      control q (i.val.base ⁻¹' Z) (extendIdeal i I) n := by
  have hb := invertible_pull D.lift (exceptional_invertible b)
  have h := (((e.factors a b).pull D.lift).unique hb).symm
  rw [D.ideal,exceptional_square D] at h
  exact h

theorem AlongCenter.trivial (e : AlongCenter I Z n) :
    (control π Z I n).support = ∅ ↔
      ∀ y, (extendIdeal π I).atPoint y = (exceptional π Z).atPoint y ^ n :=
  (e.factors a b).units (exceptional_invertible b)

theorem AlongCenter.trivial_at (e : AlongCenter I Z n) (y : T.space) :
    y ∉ (control π Z I n).support ↔
      (extendIdeal π I).atPoint y = (exceptional π Z).atPoint y ^ n := by
  rw [DefiningIdeal.mem_support,not_ne_iff]
  constructor
  · intro h
    rw [e.factors a b y,h,← Ideal.one_eq_top,mul_one]
  intro h
  have g := ((line_iff.mpr (exceptional_invertible b)).pow n).generator y
  obtain ⟨s,hs,he⟩ := g
  change (exceptional π Z).atPoint y ^ n = _ at he
  have t := e.factors a b y
  rw [h] at t
  calc
    _ = divide ((exceptional π Z).atPoint y ^ n * (control π Z I n).atPoint y)
        ((exceptional π Z).atPoint y ^ n) := (divide_cancel hs he _).symm
    _ = divide ((exceptional π Z).atPoint y ^ n * ⊤) ((exceptional π Z).atPoint y ^ n) := by
      rw [← t,← Ideal.one_eq_top,mul_one]
    _ = ⊤ := divide_cancel hs he _

theorem AlongCenter.unit_test (e : AlongCenter I Z n) (h : IsComplexManifold R)
    (t : Test I Z (π.val.base y) n) : y ∉ (control π Z I n).support := by
  rw [e.trivial_at a b,exceptional_reduced b h]
  exact RegularCenter.transform h b t

theorem AlongCenter.dense (e : AlongCenter I Z n) (hd : Dense I.supportᶜ) :
    Dense (control π Z I n).supportᶜ := by
  apply Dense.mono (compl_subset_compl.mpr (e.factors a b).subset)
  rw [extend_support]
  exact b.over.dense_preimage hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
