module

public import ANNS.ChapterIII.NaturalPrefix

/-! # ANNS III.2.71–72. Principal pullback of any center above a thin set after precomposition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000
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

/-- The marked test space L maps through S. All functions vanishing at the image
of o on S become multiples of a single element pulled back from the ideal of A. -/
structure Contact (A : Set R.space) (f : S ⟶ R) (g : L ⟶ S) (o : L.space) : Prop where
  space : IsComplexSpace L
  reduced : Reduced L
  dense : Dense ({o} : Set L.space)ᶜ
  isolated : (g ≫ f).val.base ⁻¹' A ⊆ {o}
  parameter : ∃ a ∈ (extendIdeal (g ≫ f) (vanishing R A)).atPoint o,
    Ideal.map (Pullback.sharp g o) (maximalIdeal (LocalRing S (g.val.base o))) ≤
      Ideal.span {a}

variable {u : S ⟶ T}

theorem downstairs (h : W ⊆ π.val.base ⁻¹' A) (i : L ⟶ T) :
    (extendIdeal (i ≫ π) (vanishing R A)).atPoint o ≤
      (extendIdeal i (vanishing T W)).atPoint o := by
  rw [extend_comp,extended_stalk,extended_stalk i]
  refine Ideal.map_mono ?_
  rw [extended_stalk,Ideal.map_le_iff_le_comap]
  exact ((vanishing T W).pulls_germs (vanishing R A) π).mp
    (AnalyticGeometry.vanishing_pull π (show MapsTo π.val.base W A from h)) (i.val.base o)

theorem Contact.principal (c : Contact A f g o) (e : u ≫ π = f)
    (h : W ⊆ π.val.base ⁻¹' A) (y : AnalyticSubset T W)
    (z : (g ≫ u).val.base o ∈ W) :
    ((extendIdeal (g ≫ u) (vanishing T W)).atPoint o).IsPrincipal := by
  obtain ⟨a,ha,b⟩ := c.parameter
  apply (Submodule.isPrincipal_iff _).mpr
  refine ⟨a,show _ = Ideal.span {a} from le_antisymm ?_ ?_⟩
  · rw [extend_comp,extended_stalk]
    refine le_trans (Ideal.map_mono (le_maximalIdeal ?_)) b
    rw [← DefiningIdeal.mem_support,extend_support,support_vanishing y]
    exact z
  apply Ideal.span_le.mpr
  apply singleton_subset_iff.mpr
  apply downstairs h
  rwa [Category.assoc,e]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
