module

public import ANNS.ChapterIII.RegularRestriction
public import ANNS.ChapterIII.CrossingNonremovable
public import ANNS.ChapterIII.AxisDivisor

/-! # ANNS III.2.100. The two parametrized axes and the logarithmic potential of a coordinate -/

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

abbrev plane : Opens (H 2) := ⊤
abbrev line : Opens (H 1) := ⊤

def project (i : Fin 2) : H 2 →L[ℂ] H 1 where
  toFun z _ := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ ↦ continuous_apply _

def embed (j : Fin 2) : H 1 →L[ℂ] H 2 where
  toFun z i := if i = j then z 0 else 0
  map_add' _ _ := by ext i; simp; split <;> simp
  map_smul' _ _ := by ext i; simp
  cont := continuous_pi fun i ↦ by
    by_cases h : i = j
    · simp only [h]
      exact continuous_apply _
    simp [h]
    exact continuous_const

theorem coord_embed (j : Fin 2) (z : H 1) : embed j z j = z 0 := ite_eq_left rfl
theorem other_embed (he : i ≠ j) (z : H 1) : embed j z i = 0 := ite_eq_right he

theorem project_embed (j : Fin 2) (z : H 1) : project j (embed j z) = z := by
  funext k
  rw [Subsingleton.elim k 0]
  exact coord_embed _ _

theorem embed_project (he : i ≠ j) {z : H 2} (hz : z ∈ Node.axis i) :
    embed j (project j z) = z := by
  funext k
  by_cases hk : k = j
  · subst k
    exact coord_embed _ _
  have hi : k = i := by omega
  rw [hi,other_embed he]
  exact Eq.symm hz

theorem image_axis (he : i ≠ j) : range (embed j) = Node.axis i :=
  Set.ext fun z ↦ ⟨by rintro ⟨w,rfl⟩; exact other_embed he w,
    fun hz ↦ ⟨_,embed_project he hz⟩⟩

theorem param (j : Fin 2) : ProperParam (embed j) line plane := by
  refine ⟨⟨fun _ _ ↦ (embed j).analyticAt _,fun _ _ ↦ trivial⟩,fun K hc _ ↦ ?_⟩
  have he : (line : Set (H 1)) ∩ embed j ⁻¹' K =
      project j '' ({z | embed j (project j z) = z} ∩ K) := by
    ext z
    constructor
    · exact fun hz ↦ ⟨embed j z,⟨by simp only [Set.mem_ofPred_eq,project_embed],hz.2⟩,project_embed _ _⟩
    rintro ⟨w,⟨hw,hm⟩,rfl⟩
    exact ⟨trivial,show embed j (project j w) ∈ K by rw [show embed j (project j w) = w from hw]; exact hm⟩
  rw [he]
  exact (hc.inter_left (isClosed_eq ((embed j).continuous.comp (project j).continuous)
    continuous_id)).image (project j).continuous

def logCoord {n : ℕ} (i : Fin n) := Poles.single ∘ (fun z : H n ↦ z i)

theorem log_pole {n : ℕ} (i : Fin n) (z : H n) :
    logCoord i z = ⊥ ↔ z i = 0 := by
  simp only [logCoord,Function.comp_apply,Poles.single]
  split_ifs with h
  · exact iff_of_true rfl h
  exact iff_of_false WithBot.coe_ne_bot h

theorem potential {n : ℕ} (i : Fin n) : Potential (⊤ : Opens (H n)) (logCoord i) := by
  have ha : AnalyticOnNhd ℂ (fun z : H n ↦ z i) univ :=
    fun z _ ↦ (ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt z
  apply PotentialCurrent.of_dense (Poles.log_psh isOpen_univ ha)
  intro z _
  let F (t : ℂ) : H n := Function.update z i t
  have hf : Continuous F := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simp [F,h]; exact continuous_id
    simp [F,h]; exact continuous_const
  have hz : F (z i) = z := Function.update_eq_self _ _
  have hi : F '' ({0}ᶜ : Set ℂ) ⊆ {w | logCoord i w ≠ ⊥} := by
    rintro _ ⟨t,ht,rfl⟩
    simpa [log_pole,F] using (show t ≠ 0 from ht)
  exact hz ▸ closure_mono hi (mem_closure_image hf.continuousAt (dense_compl_singleton 0 (z i)))

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
