module

public import ANNS.ChapterIII.TransportRegular

/-! # ANNS III.2.100. The pullback from potentials agrees with ordinary biholomorphic transport in III.1 -/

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

open Jacobian Transport

variable {F G : H n → H n}

theorem Potential.transport (hu : Potential V u) (h : Biholomorphic F G U V) :
    Potential U (u ∘ F) := by
  apply of_dense (proposition_2_83 hu.psh V.isOpen U.isOpen h.forward h.map)
  intro x hx
  rw [_root_.mem_closure_iff]
  intro D ho hd
  have hx' : F x ∈ (V : Set _) ∩ G ⁻¹' D := ⟨h.map hx,by rwa [mem_preimage,h.left hx]⟩
  have ht := h.backward.continuousOn.isOpen_inter_preimage V.isOpen ho
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := _root_.mem_closure_iff.mp (hu.dense (h.map hx)) _ ht hx'
  exact ⟨G y,hy',show u (F (G y)) ≠ ⊥ by rwa [h.right hy]⟩

theorem change_chart (h : Biholomorphic F G U V) (hu : Potential V u) :
    pullCurrent h (current V u) = current U (u ∘ F) := by
  rw [current,current,hessianCurrent,hessianCurrent,map_smul,formula_125_currents h,
    formula_125_currents h,pull_regular h hu.integrable (hu.transport h).integrable]
  rfl

theorem biholomorphic_iff {S : CoeffCurrent V} {T : CoeffCurrent U}
    (h : Biholomorphic F G U V) (hu : HasPotential S u) :
    Pull F S T ↔ T = pullCurrent h S := by
  have ht : Pull F S (pullCurrent h S) :=
    ⟨h.forward,h.map,_,hu,hu.1.transport h,by rw [hu.2,change_chart h hu.1]⟩
  exact ⟨fun hh ↦ hh.unique ht,fun he ↦ he.symm ▸ ht⟩

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
