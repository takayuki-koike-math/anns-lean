module

public import ANNS.ChapterIII.MonomialPanelChart

/-! # ANNS III.2.71–72. Ratio charts exist over the entire image of an adapted chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

theorem panel (a : Form R Z x m (n+1)) (d : BlowsUp (vanishing R Z) π)
    (hy : π.val.base y ∈ range a.map.val.base) : Nonempty (Panel π y a) := by
  obtain ⟨⟨P⟩,⟨Q⟩⟩ := factors m n
  obtain ⟨L,u,⟨A⟩,⟨B⟩⟩ := model_squares P Q a d
  obtain ⟨z,hz⟩ := A.above hy
  obtain ⟨i,q,hq⟩ := ratio_cover Q (B.lift.val.base z)
  let _ := ratioMap_open Q i
  obtain ⟨D,g,k,r,hg,hr,he,_,hu⟩ :=
    overlap_chart (ratioMap Q i) B.lift (p := q) (y := z) hq (order m i)
  have hs (w : D) :
      (project P Q).val.base ((ratioMap Q i).val.base (k.val.base w)) =
      (coordinates P a).val.base ((g ≫ u).val.base w) := by
    exact (congrArg (project P Q).val.base (map_comp _ _ he w).symm).trans (B.point (g.val.base w))
  have ht (w : D) :=
    read_ordered P Q a (i := i) (k.val.base w) ((g ≫ u).val.base w) (hs w)
  refine ⟨D,g ≫ A.lift,inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
    (g.val ≫ A.lift.val)),r,(congrArg A.lift.val.base hr).trans hz,
    g ≫ u,by rw [Category.assoc,A.comm,Category.assoc],i,?_,?_,?_⟩
  · intro w j
    rw [(ht w).1,hu,order_left]
  · intro w
    rw [(ht w).2.1,hu,order_lead]
  intro w l hl
  rcases Fin.eq_self_or_eq_succAbove i l with rfl|⟨j,rfl⟩
  · exact (hl rfl).elim
  rw [(ht w).2.2 j,hu,hu,order_lead,order_ratio]

theorem panel_at (a : Form R Z x m (n+1)) (d : BlowsUp (vanishing R Z) π)
    (hy : π.val.base y = x) : Nonempty (Panel π y a) :=
  panel a d ⟨a.center,a.here.trans hy.symm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
