module

public import ANNS.ChapterIII.NaturalContactLift

/-! # ANNS III.2.71–72. A one-coordinate criterion for contact over a discrete subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

/-- Each point has a neighborhood containing no other point of A. -/
def Scattered (R : LocRingSpC) (A : Set R.space) : Prop :=
  ∀ x : R.space, ∀ᶠ y in 𝓝 x, y ∈ A → y = x

theorem Scattered.maximal (h : Scattered R A) (x : R.space) :
    maximalIdeal (LocalRing R x) ≤ (vanishing R A).atPoint x := by
  rw [← point_stalk]
  exact vanishing_le (h x)

theorem Contact.of_parameter (h : IsComplexSpace L) (v : Reduced L)
    (d : Dense ({o} : Set L.space)ᶜ)
    (i : (g ≫ f).val.base ⁻¹' A ⊆ {o}) (s : Scattered R A)
    (a : LocalRing R ((g ≫ f).val.base o)) (ha : a ∈ maximalIdeal _)
    (c : Ideal.map (Pullback.sharp g o) (maximalIdeal (LocalRing S (g.val.base o))) ≤
      Ideal.span {Pullback.sharp (g ≫ f) o a}) : Contact A f g o := by
  refine ⟨h,v,d,i,_,?_,c⟩
  rw [extended_stalk]
  exact Ideal.mem_map_of_mem _ (s.maximal _ ha)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
