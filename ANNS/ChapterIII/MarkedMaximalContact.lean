module

public import ANNS.ChapterIII.MarkedContactGeometry

/-! # ANNS III.2.71–72. Local existence of a smooth hypersurface of maximal contact for every marked ideal of maximal order -/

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

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}

/-- A geometric statement, quantified over actual smooth blowup sequences.
The fixed hypersurface is chosen before the sequence. -/
def MaximalContact (A : FiniteIdeal R) (m : ℕ) (W : Set R.space) : Prop :=
  Smooth R W ∧ PureCodim R W 1 ∧ locus A.ideal m ⊆ W ∧
    ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {D : FiniteIdeal T} (r : Route π k),
      r.Follow A m D → Smooth T (r.strictImage W) ∧ PureCodim T (r.strictImage W) 1 ∧
        locus D.ideal m ⊆ r.strictImage W

theorem Contact.geometric (c : Contact h A n B) :
    MaximalContact A (1+n) B.ideal.support := by
  refine ⟨c.toSimpleEquation.smooth h,c.toSimpleEquation.codimension h,c.subset,?_⟩
  intro T π k D r f
  obtain ⟨w,v,u,_⟩ := f.hypersurface c
  exact ⟨w,v,u⟩

theorem maximal_contact (h : IsComplexManifold R) (hn : 0 < n)
    (w : SurfaceDescent.HasOrder (A.atPoint x) n) :
    ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
      ∃ (y : T.space) (W : Set T.space), i.val.base y = x ∧ y ∈ W ∧
        MaximalOrder (A.pull i).ideal n ∧ MaximalContact (A.pull i) n W := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one,Nat.add_comm d 1] at w ⊢
  obtain ⟨T,i,hi,B,y,hy,c,he⟩ := local_contact h (A := A) w
  exact ⟨T,i,hi,y,B.ideal.support,hy,he,c.maximal,c.geometric⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
