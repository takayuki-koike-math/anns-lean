module

public import ANNS.ChapterIII.NaturalBranches

/-! # ANNS III.2.71–72. Lifts through arbitrary finite composites, including isomorphism padding -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

/-- A test with n successive changes of the source before the two-branch test. -/
inductive Trial (A : Set R.space) : ℕ → {S : LocRingSpC} → (S ⟶ R) → Prop
  | stop {S : LocRingSpC} {f : S ⟶ R} {q : S.space} {B C : Set R.space}
      (c : Both A f q B C) : Trial A 0 f
  | step {n : ℕ} {L S : LocRingSpC} {f : S ⟶ R} {g : L ⟶ S} {o : L.space}
      (c : Contact A f g o) (t : Trial A n (g ≫ f)) : Trial A (n+1) f

theorem advance (s : Steps ρ W n) {D : LocRingSpC} {u : D ⟶ T}
    (w : W ⊆ π.val.base ⁻¹' A) (t : Trial A (n+k) (u ≫ π)) :
    ∃ (L : LocRingSpC) (v : L ⟶ S), Trial A k (v ≫ ρ ≫ π) := by
  induction s generalizing D k with
  | iso e =>
    obtain ⟨j,hj⟩ := iso_of_empty e
    rw [Nat.zero_add] at t
    exact ⟨_,u ≫ j.inv,by rw [← hj,Category.assoc,Iso.inv_hom_id_assoc]; exact t⟩
  | single b y =>
    rw [Nat.add_comm] at t
    cases t with
    | step c a =>
      obtain ⟨v,hv⟩ := c.lift (u := u) (π := π) rfl (y.trans w) b
      exact ⟨_,v,by rw [← Category.assoc,hv,Category.assoc]; exact a⟩
  | @comp T X Y b a W m n s l ih jh =>
    rw [Nat.add_assoc] at t
    obtain ⟨Q,v,hv⟩ := ih w t
    have w' : b.val.base ⁻¹' W ⊆ (b ≫ π).val.base ⁻¹' A := preimage_mono w
    obtain ⟨E,z,hz⟩ := jh w' hv
    exact ⟨_,z,by rw [Category.assoc]; exact hz⟩

theorem Trial.lifts (t : Trial A n f) (s : Steps π A n) :
    ∃ (L : LocRingSpC) (v : L ⟶ T) (q : L.space) (B C : Set R.space),
      Both A (v ≫ π) q B C := by
  have l : Trial A (n+0) (f ≫ 𝟙 R) := by rwa [Category.comp_id]
  obtain ⟨L,v,hv⟩ := advance (π := 𝟙 R) s (show A ⊆ (𝟙 R : R ⟶ R).val.base ⁻¹' A from
    Subset.rfl) l
  rw [Category.comp_id] at hv
  cases hv with
  | stop c => exact ⟨_,v,_,_,_,c⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
