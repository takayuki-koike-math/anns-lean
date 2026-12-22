module

public import ANNS.ChapterIII.BlowupAdaptedFrame

/-! # ANNS III.2.71–72. Open coordinates for a nowhere dense smooth center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

structure Form (R : LocRingSpC) (Z : Set R.space) (x : R.space) (m r : ℕ) where
  domain : Opens (H (m+r))
  map : model domain ⟶ R
  immersion : LocallyRingedSpace.IsOpenImmersion map.val
  center : domain
  zero : center.val = 0
  here : map.val.base center = x
  equation : ∀ q : domain, map.val.base q ∈ Z ↔ Slice.last m r q.val = 0

attribute [local instance] Form.immersion

def ofFrame (h : IsComplexManifold R) {x : Z} (a : Slice.Frame h.chart.atlas x m r) :
    Form R Z x.val m r where
  domain := target ⟨m+r,a.e⟩
  map := morphism (param_regular a.admitted) ≫ h.chart.identification.hom
  immersion := by
    let _ := param_open a.admitted
    let _ := iso_open h.chart.identification
    exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      ((morphism (param_regular a.admitted)).val ≫ h.chart.identification.hom.val))
  center := ⟨_,a.e.map_source a.mem⟩
  zero := a.zero
  here := a.e.left_inv a.mem
  equation := by
    intro q
    change a.e.symm q.val ∈ Z ↔ _
    rw [a.locus _ (a.e.map_target q.property),a.e.right_inv q.property]

theorem Form.positive (a : Form R Z x m r) (hd : Dense Zᶜ) : 0 < r := by
  have hc := dense_open a.map hd
  obtain ⟨q,_,hq⟩ := hc.inter_open_nonempty _ isOpen_univ ⟨a.center,trivial⟩
  by_contra! hr
  apply hq
  apply (a.equation q).mpr
  funext j
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hr j.val.zero_le) j.isLt)

theorem form (h : IsComplexManifold R) (hz : Smooth R Z)
    (hd : Dense Zᶜ) (hx : x ∈ Z) :
    ∃ m n, Nonempty (Form R Z x m (n+1)) := by
  obtain ⟨m,r,⟨a⟩⟩ := frame h hz ⟨x,hx⟩
  have hp := (ofFrame h a).positive hd
  cases r with
  | zero => exact (lt_irrefl _ hp).elim
  | succ n => exact ⟨m,n,⟨ofFrame h a⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted
