module

public import ANNS.ChapterIII.PluriharmonicDifference
public import ANNS.ChapterIII.PshAtlasDensity

/-! # ANNS III.2.100. Admissible plurisubharmonic potentials on arbitrary, possibly disconnected, open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

open ComplexGeometry.Atlas (NontrivialComponents)

structure Potential (Ω : Opens (H n)) (u : H n → WithBot ℝ) : Prop where
  integrable : L1 Ω (realValue u)
  repr : RepOn Ω (realValue u) u

theorem Potential.mono (hu : Potential Ω u) (hi : U ≤ Ω) : Potential U u :=
  ⟨hu.integrable.mono_set hi,hu.repr.mono hi⟩

theorem Potential.psh (hu : Potential Ω u) : Psh Ω u := hu.repr.psh

theorem Potential.finite (hu : Potential Ω u) :
    ∀ᵐ z ∂MeasureTheory.volume.restrict (Ω : Set (H n)),u z ≠ ⊥ := by
  filter_upwards [hu.repr.ae] with z hz
  rw [hz]
  exact WithBot.coe_ne_bot

theorem Potential.dense (hu : Potential Ω u) :
    (Ω : Set (H n)) ⊆ closure {z | u z ≠ ⊥} := dense_finite Ω.isOpen hu.finite

theorem of_dense (hp : Psh Ω u) (hd : (Ω : Set (H n)) ⊆ closure {z | u z ≠ ⊥}) :
    Potential Ω u := by
  have hh (x) (hx : x ∈ Ω) := hp.local_ball MeasureTheory.volume Ω.isOpen hx (hd hx)
  have he : ∀ᵐ z ∂MeasureTheory.volume.restrict (Ω : Set (H n)),u z ≠ ⊥ := by
    apply ae_from_local
    intro x hx
    obtain ⟨V,hV,_,ha,_⟩ := hh x hx
    exact ⟨V,hV,ha⟩
  refine ⟨?_,hp,?_⟩
  · intro x hx
    obtain ⟨V,hV,_,_,hi⟩ := hh x hx
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hi⟩
  filter_upwards [he] with z hz
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hz
  simp [Plane.ofReal,realValue,← hb]

theorem admissible_iff (hp : Psh Ω u) :
    Potential Ω u ↔ NontrivialComponents Ω u := by
  constructor
  · intro hu x hx
    exact (_root_.mem_closure_iff.mp (hu.dense hx)) _ Ω.isOpen.connectedComponentIn
      (mem_connectedComponentIn hx)
  intro hc
  apply of_dense hp
  intro z hz
  exact (hp.mono (connectedComponentIn_subset _ z)).dense MeasureTheory.volume
    Ω.isOpen.connectedComponentIn isPreconnected_connectedComponentIn (hc z hz)
    (mem_connectedComponentIn hz)

def current (Ω : Opens (H n)) (u : H n → WithBot ℝ) :=
  hessianCurrent Ω (realValue u)

theorem current_eq (hu : Potential Ω u) (hv : Potential Ω v) :
    current Ω u = current Ω v ↔ Shift Ω u v :=
  shift_iff hu.integrable hv.integrable hu.repr hv.repr

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
