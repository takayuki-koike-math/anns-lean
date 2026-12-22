module

public import ANNS.ChapterIII.NadelLocalModel
public import ANNS.ChapterIII.StalkConditions

/-! # ANNS III.2.134. The ideal sheaf defined by intrinsic integrability on a manifold of variable dimension -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier


open Atlas ComplexTangent HodgeVolume ChartModel
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {a c : Chart X}
    (ha : A.Admits a) {x : X} {φ ψ : X → EReal} {f : X → ℂ}

open LocalCoordinates AnalyticGeometry QuotientCoherence
variable (h : LocallyEquivalentToPsh A φ)

include h in
theorem LocallyEquivalentToPsh.point (x : X) :
    ∃ I : Ideal (LocalRing A.object x), ∀ (U : Opens X) (hx : x ∈ U) (s : A.Ring U),
      A.object.space.presheaf.germ U x hx s ∈ I ↔ LocalMass A φ (Atlas.extend s) x := by
  obtain ⟨a,ha,hx,J,_,he⟩ := h.model x
  let y : target a := ⟨a.e x,a.e.map_source hx⟩
  have hm : param a y = x := a.e.left_inv hx
  rw [← hm]
  exact ⟨Ideal.comap (localMap (Atlas.morphism (param_regular ha)) y) (J.atPoint y),he y⟩

def intrinsic (h : LocallyEquivalentToPsh A φ) : DefiningIdeal A.object :=
  conditions (R := A.object) (fun x ↦ (h.point x).choose)

theorem intrinsic_at_germ {U : Opens X} (hx : x ∈ U) (s : A.Ring U) :
    A.object.space.presheaf.germ U x hx s ∈ (intrinsic h).atPoint x ↔
      LocalMass A φ (Atlas.extend s) x := by
  constructor
  · exact fun hz ↦ ((h.point x).choose_spec U hx s).mp (condition_le
      (R := A.object) (fun y ↦ (h.point y).choose) x hz)
  intro hz
  obtain ⟨S,hS,ho,hy⟩ := _root_.mem_nhds_iff.mp (hz.eventually.and (U.isOpen.mem_nhds hx))
  let V : Opens X := ⟨S,ho⟩
  let i : V ⟶ U := homOfLE (show V ≤ U from fun _ hv ↦ (hS hv).2)
  apply ((intrinsic h).germ_mem_iff hx s).mpr
  refine ⟨V,i,hy,?_⟩
  intro y hv
  exact ((h.point y).choose_spec V hv _).mpr
    ((hS hv).1.congr (extend_res i s hv).symm)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
