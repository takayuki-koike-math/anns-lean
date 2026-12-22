module

public import ANNS.ChapterIII.CoordinateAxes

/-! # ANNS III.2.100. Connectedness does not prevent an entire regular branch from lying in the polar set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

theorem connected : IsConnected (Node.J.support : Set (H 2)) := by
  rw [Node.support,← image_axis (show (0:Fin 2) ≠ 1 from zero_ne_one),
    ← image_axis (show (1:Fin 2) ≠ 0 from one_ne_zero)]
  change IsConnected (range (embed 1) ∪ range (embed 0) : Set (H 2))
  exact IsConnected.union ⟨(0:H 2),⟨0,map_zero _⟩,⟨0,map_zero _⟩⟩
    (isConnected_range (embed 1).continuous) (isConnected_range (embed 0).continuous)

theorem log_self (i : Fin 2) : logCoord i ∘ embed i = logCoord (0 : Fin 1) :=
  funext fun z ↦ congrArg Poles.single (coord_embed i z)

theorem log_other (he : i ≠ j) (z : H 1) : logCoord i (embed j z) = ⊥ :=
  (log_pole _ _).mpr (other_embed he z)

theorem no_pull (he : i ≠ j) :
    ¬ ∃ S : Field (Current line) 1,Pull (embed j) (current plane (logCoord i)) S := by
  rintro ⟨S,hS⟩
  obtain ⟨hp,_⟩ := hS.potential (u := logCoord i) ⟨potential i,rfl⟩
  have hh : ∀ᵐ z ∂(MeasureTheory.volume : Measure (H 1)),
      (logCoord i ∘ embed j) z ≠ ⊥ := by simpa [line] using hp.finite
  obtain ⟨z,hz⟩ := hh.exists
  exact hz (log_other he z)

theorem no_mass (he : i ≠ j) {B : Set (H 2)} (hc : IsCompact B)
    {w : H 1} (hb : B ∈ 𝓝 (embed j w)) :
    ¬ ((param j).piece hc (subset_univ B)).Admissible (logCoord i) := by
  let P := (param j).piece hc (subset_univ B)
  intro h
  let e := Atlas.Paired.join 1
  let F := (embed j) ∘ e
  have hz : F (e.symm w) = embed j w := by simp [F]
  have hm : P.box ∈ 𝓝 (e.symm w) := by
    have hf : Continuous F := (embed j).continuous.comp e.continuous
    have hi : F ⁻¹' B ∈ 𝓝 (e.symm w) := hf.continuousAt (by rwa [hz])
    exact mem_of_superset hi (fun _ hw ↦ ⟨trivial,hw⟩)
  have hd := Measure.dense_of_ae ((ae_restrict_iff' P.compact.measurableSet).mp h.finite)
  obtain ⟨z,hz',hv⟩ := mem_closure_iff_nhds.mp (hd (e.symm w)) _ hm
  have hn : 0 < Frame.J (P.L z) := Frame.gram_positive (embed j).differentiableAt
    (project j).differentiableAt (Eventually.of_forall (project_embed j))
  exact hv hz' hn.ne' (log_other he _)

theorem crossing_2_100 :
    IsConnected (Node.J.support : Set (H 2)) ∧ Potential plane (logCoord 0) ∧
    (∀ z ∈ Node.axis 0,logCoord 0 z = ⊥) ∧
    (∃ z ∈ Node.axis 1,logCoord 0 z ≠ ⊥) ∧
    ¬ ∃ S : Field (Current line) 1,Pull (embed 1) (current plane (logCoord 0)) S :=
  ⟨connected,potential _,fun _ h ↦ (log_pole _ _).mpr h,
    ⟨embed 0 1,other_embed one_ne_zero _,fun h ↦
      one_ne_zero ((coord_embed 0 1).symm.trans ((log_pole _ _).mp h))⟩,
    no_pull zero_ne_one⟩

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
