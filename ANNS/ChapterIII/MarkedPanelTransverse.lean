module

public import ANNS.ChapterIII.MarkedTransverseAlong

/-! # ANNS III.2.71–72. Transporting the transverse relation across the blowup chart -/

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

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
variable {A B M : FiniteIdeal R} (h : IsComplexManifold R) (b : Stage π Z)

theorem along_panel (c : Panel π y a) (q : c.dom) (v : AlongCenter A.ideal Z d) :
    Ideal.map (Pullback.sharp c.down q) ((A.pull a.map).atPoint (c.down.val.base q)) =
      (extendIdeal c.map (exceptional π Z)).atPoint q ^ d *
        ((A.up b v).pull c.map).atPoint q := by
  have t := (v.factors A.finite b).pull c.map q
  rw [← extend_comp,c.comm,extend_comp,extended_stalk c.down] at t
  exact t

theorem along_off (v : AlongCenter A.ideal Z d) (i : L ⟶ T)
    (he : range i.val.base = π.val.base ⁻¹' Zᶜ) :
    (A.up b v).pull i = A.pull (i ≫ π) := by
  rw [FiniteIdeal.pull_comp]
  apply FiniteIdeal.ext
  intro z
  rw [FiniteIdeal.pull_at,FiniteIdeal.pull_at]
  exact congrArg (Ideal.map (Pullback.sharp i z))
    (v.off A.finite b (he.le ⟨z,rfl⟩))

namespace TransverseAlong
variable (e : TransverseAlong M A B) (u : AlongCenter M.ideal Z 1)
    (v : AlongCenter A.ideal Z (d+1)) (w : AlongCenter B.ideal Z d)
include e h

theorem on_panel (c : Panel π y a) (hy : y ∈ (M.up b u).ideal.support) :
    Transverse (constants T y) ((M.up b u).atPoint y) ((A.up b v).atPoint y)
      ((B.up b w).atPoint y) := by
  have hm : π.val.base y ∈ M.ideal.support := by
    have t := (u.factors M.finite b).subset hy
    rwa [extend_support] at t
  have hw : c.down.val.base c.p ∈ (M.pull a.map).ideal.support := by
    rw [show (M.pull a.map).ideal.support = _ from extend_support a.map M.ideal,mem_preimage,
      ← c.point,c.here]
    exact hm
  have z := e.pull a.map _ hw
  rw [← c.here]
  apply (transverse_open c.map c.p).mp
  have hp := along_panel b c c.p u
  rw [pow_one] at hp
  apply z.up (panel_lift c c.p) _ hp _ (along_panel b c c.p v) (along_panel b c c.p w)
  · rw [exceptional_reduced b h]
    exact c.factor_exceptional c.p
  · change c.p ∈ (extendIdeal c.map (M.up b u).ideal).support
    rwa [extend_support,mem_preimage,c.here]

end TransverseAlong

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
