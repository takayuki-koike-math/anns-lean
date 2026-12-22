module

public import ANNS.ChapterIII.MarkedParameters

/-! # ANNS III.2.71–72. The derivative criterion for a smooth submanifold in its ambient space -/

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

attribute [local instance] Adapted.Form.immersion Patch.immersion

def normalSlots (m r : ℕ) : Fin r ↪ Fin (m+r) where
  toFun := Fin.natAdd m
  inj' := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (show m + i.val = m + j.val from congrArg Fin.val he))

theorem pre_flat (u : Adapted.Form R Z x m r) :
    u.map.val.base ⁻¹' Z = flat u.domain (normalSlots m r) := by
  ext q
  rw [mem_preimage,u.equation]
  exact ⟨fun h i => congrFun h i,fun h => funext fun i => h i⟩

theorem form_frame (u : Adapted.Form R Z x m r) (hx : x ∈ Z) :
    Nonempty (Frame (constants R x) ((vanishing R Z).atPoint x) (Fin r)) := by
  have hp : u.center ∈ flat u.domain (normalSlots m r) := by
    rw [← pre_flat u,mem_preimage,u.here]
    exact hx
  rw [← u.here]
  refine ⟨(flatFrame (v := normalSlots m r) u.center hp).pull
    (openStalk u.map u.center) (compatible u.map u.center) ?_⟩
  rw [← pre_flat u]
  exact AnalyticGeometry.map_open u.map Z u.center

theorem normal_frame (h : IsComplexManifold R) (hz : Smooth R Z) (hx : x ∈ Z) :
    ∃ r, Nonempty (Frame (constants R x) ((vanishing R Z).atPoint x) (Fin r)) := by
  obtain ⟨m,r,⟨a⟩⟩ := Adapted.frame h hz ⟨x,hx⟩
  exact ⟨r,form_frame (Adapted.ofFrame h a) hx⟩

theorem maximal_frame (h : IsComplexManifold R) (p : R.space) :
    ∃ r, Nonempty (Frame (constants R p) (maximalIdeal (LocalRing R p)) (Fin r)) := by
  let a := h.chart.patches p
  rw [← a.atCenter]
  refine ⟨a.dim,?_⟩
  let e := openStalk a.i a.center
  exact ⟨(modelFrame a.center).pull e (compatible a.i a.center)
    (map_maximalIdeal_of_surjective e.toRingHom e.surjective)⟩

theorem normal_test (h : IsComplexManifold R) (hz : Smooth R Z) (hx : x ∈ Z)
    {D : Ideal (LocalRing R x)} :
    jet (constants R x) D k ≤ (vanishing R Z).atPoint x ↔
      D ≤ (vanishing R Z).atPoint x ^ (k+1) := by
  obtain ⟨_,⟨w⟩⟩ := normal_frame h hz hx
  exact w.criterion

theorem point_test (h : IsComplexManifold R) (x : R.space) {D : Ideal (LocalRing R x)} :
    jet (constants R x) D k ≤ maximalIdeal (LocalRing R x) ↔
      D ≤ maximalIdeal (LocalRing R x) ^ (k+1) := by
  obtain ⟨_,⟨w⟩⟩ := maximal_frame h x
  exact w.criterion

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
