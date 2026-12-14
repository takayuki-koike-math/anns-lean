module

public import ANNS.ChapterI.TorusCellSection
public import ANNS.ChapterI.TorusCompactMeasure

/-! # Almost-everywhere periodic locally Lp data descend to the actual torus

Only a.e. invariance under each integer translation is required. Countability
of the lattice gives one common null set, and the explicit fundamental-cell
section then descends the data. Conversely Haar-a.e. equality lifts to
Lebesgue-a.e. equality on the whole covering space, using compact domination.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace ANNS.TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def AEPeriodic {n : ℕ} {F : Type*} (f : (Fin n → ℝ) → F) : Prop :=
  ∀ k : Fin n → ℤ,(fun x ↦ f (x+fun i ↦ (k i : ℝ))) =ᵐ[volume] f

theorem quotient_fiber_int {n : ℕ} {x y : Fin n → ℝ}
    (h : quotientMap n y=quotientMap n x) :
    ∃ k : Fin n → ℤ,y=x+fun i ↦ (k i : ℝ) := by
  have hi (i : Fin n) : ∃ k : ℤ,(k : ℝ)=y i-x i := by
    have he : ((y i-x i : ℝ) : AddCircle (1 : ℝ))=0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun h i)
    simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
  choose k hk using hi
  refine ⟨k,?_⟩
  ext i
  change y i=x i+(k i : ℝ)
  rw [hk i]
  ring

theorem cell_descent_lift_ae {n : ℕ} {F : Type*} {f : (Fin n → ℝ) → F}
    (hf : AEPeriodic f) (a : Fin n → ℝ) : lift (f ∘ cellSection a) =ᵐ[volume] f := by
  filter_upwards [ae_all_iff.mpr hf] with x hx
  obtain ⟨k,hk⟩ := quotient_fiber_int (quotient_cellSection a (quotientMap n x))
  change f (cellSection a (quotientMap n x))=f x
  rw [hk]
  exact hx k

theorem lift_ae_eq_compact {n : ℕ} {F : Type*} {f g : Torus n → F}
    (h : f =ᵐ[haar n] g) {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    lift f =ᵐ[volume.restrict K] lift g := by
  obtain ⟨C,hC⟩ := compact_map_le hK
  have hm : f =ᵐ[(volume.restrict K).map (quotientMap n)] g :=
    (ae_mono hC) (Measure.ae_smul_measure h C)
  exact ae_of_ae_map (quotientMap_continuous n).measurable.aemeasurable hm

theorem lift_ae_eq {n : ℕ} {F : Type*} {f g : Torus n → F}
    (h : f =ᵐ[haar n] g) : lift f =ᵐ[volume] lift g := by
  have hu : (⋃ m : ℕ,Metric.closedBall (0 : Fin n → ℝ) (m : ℝ))=univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨m,by simpa only [Metric.mem_closedBall,dist_zero_right] using hm.le⟩
  have he := (ae_eq_restrict_iUnion_iff
    (fun m : ℕ ↦ Metric.closedBall (0 : Fin n → ℝ) (m : ℝ)) (lift f) (lift g)).mpr
      (fun m ↦ lift_ae_eq_compact h (isCompact_closedBall 0 (m : ℝ)))
  simpa only [hu,Measure.restrict_univ] using he

theorem exists_torusLp_of_aePeriodic {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : (Fin n → ℝ) → F}
    (hf : LocalLp.On f p volume univ) (hp : AEPeriodic f) :
    ∃ u : Lp F p (haar n),lift (u : Torus n → F) =ᵐ[volume] f := by
  let g := f ∘ cellSection (0 : Fin n → ℝ)
  have hg : MemLp g p (haar n) := descend_memLp hf 0
  refine ⟨hg.toLp g,?_⟩
  exact (lift_ae_eq hg.coeFn_toLp).trans (cell_descent_lift_ae hp 0)

theorem aePeriodic_of_lift {n : ℕ} {F : Type*} (f : Torus n → F) : AEPeriodic (lift f) := by
  intro k
  exact Filter.Eventually.of_forall (lift_int_periodic f k)

end ANNS.TorusL2
