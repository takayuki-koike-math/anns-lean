module

public import ANNS.ChapterIII.PositivePotentialCurrent
public import ANNS.ChapterIII.PshHolomorphicPull

/-! # ANNS III.2.100. Independence of the integrability condition and the pullback under an arbitrary holomorphic map -/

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

variable {F : H m → H n} {S : CoeffCurrent Ω} {T : CoeffCurrent W}

theorem Shift.comp (he : Shift Ω u v) (hF : AnalyticOnNhd ℂ F W)
    (hm : MapsTo F W Ω) : Shift W (u ∘ F) (v ∘ F) := by
  obtain ⟨r,hr,he⟩ := he
  exact ⟨r ∘ F,fun z hz ↦ (hr _ (hm hz)).comp (hF z hz),fun _ hz ↦ he (hm hz)⟩

theorem Shift.finite_iff (he : Shift Ω u v) (hx : x ∈ Ω) : u x ≠ ⊥ ↔ v x ≠ ⊥ := by
  obtain ⟨r,_,he⟩ := he
  simp [he hx,Plane.ofReal]

theorem Shift.admissible (he : Shift Ω u v) :
    NontrivialComponents Ω u ↔ NontrivialComponents Ω v := by
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  apply exists_congr
  intro y
  exact and_congr_right (fun hy ↦ he.finite_iff (connectedComponentIn_subset _ z hy))

theorem Potential.pull (hu : Potential Ω u)
    (hF : AnalyticOnNhd ℂ F W) (hm : MapsTo F W Ω)
    (ha : NontrivialComponents W (u ∘ F)) : Potential W (u ∘ F) :=
  (admissible_iff (proposition_2_83 hu.psh Ω.isOpen W.isOpen hF hm)).mpr ha

theorem independent (hu : Potential Ω u) (hv : Potential Ω v)
    (he : current Ω u = current Ω v) (hF : AnalyticOnNhd ℂ F W) (hm : MapsTo F W Ω)
    (ha : NontrivialComponents W (u ∘ F)) :
    Potential W (v ∘ F) ∧ current W (u ∘ F) = current W (v ∘ F) := by
  have hl := ((current_eq hu hv).mp he).comp hF hm
  have hp := hv.pull hF hm (hl.admissible.mp ha)
  exact ⟨hp,(current_eq (hu.pull hF hm ha) hp).mpr hl⟩

def HasPotential (S : CoeffCurrent Ω) (u : H n → WithBot ℝ) : Prop :=
  Potential Ω u ∧ S = current Ω u

def Pull (F : H m → H n) (S : CoeffCurrent Ω) (T : CoeffCurrent W) : Prop :=
  AnalyticOnNhd ℂ F W ∧ MapsTo F W Ω ∧
    ∃ u, HasPotential S u ∧ HasPotential T (u ∘ F)

theorem Pull.positive (ht : Pull F S T) : ClosedPositive T := by
  obtain ⟨_,_,_,_,hp,rfl⟩ := ht
  exact hp.positive

theorem Pull.unique {T' : CoeffCurrent W} (ht : Pull F S T) (ht' : Pull F S T') :
    T = T' := by
  obtain ⟨hF,hm,u,⟨hu,rfl⟩,hp,rfl⟩ := ht
  obtain ⟨_,_,v,⟨hv,he⟩,_,rfl⟩ := ht'
  exact (independent hu hv he hF hm ((admissible_iff hp.psh).mp hp)).2

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
