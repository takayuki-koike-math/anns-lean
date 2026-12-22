module

public import ANNS.ChapterIII.NadelPsh
public import ANNS.ChapterIII.NadelIntrinsic

/-! # ANNS III.2.134. Local models for intrinsic multiplier ideals via the open-immersion stalk map -/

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

open LocalCoordinates

/-- Locally, the integrability tests agree with those of a psh weight. This
includes changes on null sets and addition of a smooth function. -/
def LocallyEquivalentToPsh (A : Atlas X) (φ : X → EReal) : Prop :=
  ∀ x : X,∃ (U : Opens X) (u : X → WithBot ℝ),x ∈ U ∧ A.PshOn u U ∧
    ∀ y ∈ U,∀ f : X → ℂ,LocalMass A (extended ∘ u) f y ↔ LocalMass A φ f y

theorem LocallyEquivalentToPsh.psh {u : X → WithBot ℝ} (h : A.PshOn u univ) :
    LocallyEquivalentToPsh A (extended ∘ u) :=
  fun _ ↦ ⟨⊤,u,trivial,h,fun _ _ _ ↦ Iff.rfl⟩

include ha in
theorem cut_chart (U : Opens X) : A.Admits ⟨a.dim,a.e.restrOpen U U.isOpen⟩ :=
  admits_of_inverse _ (fun _ hz ↦ good_chart ha hz.1)
    (fun _ hz ↦ inverse_regular ha hz.1)

def MatchesChart (A : Atlas X) (φ : X → EReal) (a : Chart X) (ha : A.Admits a)
    (J : DefiningIdeal (domain (target a)).object) : Prop :=
  ∀ (y : target a) (U : Opens X) (hy : param a y ∈ U) (s : A.Ring U),
    localMap (Atlas.morphism (param_regular ha)) y
      (A.object.space.presheaf.germ U (param a y) hy s) ∈ J.atPoint y ↔
      LocalMass A φ (Atlas.extend s) (param a y)

theorem LocallyEquivalentToPsh.model (h : LocallyEquivalentToPsh A φ) (x : X) :
    ∃ (a : Chart X) (ha : A.Admits a), x ∈ a.e.source ∧
      ∃ J : DefiningIdeal (domain (target a)).object,J.IsCoherent ∧ MatchesChart A φ a ha J := by
  obtain ⟨U,u,hx,hu,he⟩ := h x
  let a : Chart X := ⟨(A.chart x).dim,(A.chart x).e.restrOpen U U.isOpen⟩
  have ha : A.Admits a := cut_chart (A.admits_chart x) U
  have hs : x ∈ a.e.source := ⟨A.mem x,hx⟩
  have hi (y : target a) : param a y ∈ U := (a.e.map_target y.property).2
  have hp : (domain (target a)).PshOn (u ∘ param a) univ :=
    hu.comp (fun y _ ↦ param_regular ha y) (fun y _ ↦ hi y)
  let : LocallyCompactSpace (target a) := (target a).isOpen.locallyCompactSpace
  let G := coordMetric a ⟨a.e x,a.e.map_source hs⟩
  refine ⟨a,ha,hs,pshIdeal (dV G) hp,theorem_2_134_psh G hp,?_⟩
  intro y V hy s
  refine (mapped_germ (param_regular ha) (psh_admissible (dV G) hp) y hy s).trans ?_
  exact (near_param_chart (φ := extended ∘ u) ha G (A.admits_chart (param a y))
    y (A.mem _)).trans (he _ (hi y) _)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
