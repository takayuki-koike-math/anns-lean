module

public import ANNS.ChapterI.TorusAEPeriodicDescent
public import ANNS.ChapterI.ComplexTorusLocalL2
public import ANNS.ChapterI.ComplexTorusLattice

/-! # A.e. periodic locally L2 functions on complex space give torus L2 classes

The real coordinate equivalence preserves the actual Euclidean volume.
All integer translations are in these real/imaginary coordinates; no
global L2 assumption is imposed on the periodic covering function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace ANNS.ComplexTorus
open WeakWirtinger

theorem localLp_real_coordinates {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : Space n → F} (hf : LocalLp.On f p volume univ) :
    LocalLp.On (f ∘ (coordinates n).symm) p volume univ := by
  apply (LocalLp.on_iff_compact isOpen_univ).mpr
  intro K _ hK
  have hmp := (coordinates_symm_measurePreserving n).restrict_preimage
    (hK.image (coordinates n).symm.continuous).measurableSet
  have he : (coordinates n).symm ⁻¹' ((coordinates n).symm '' K)=K :=
    preimage_image_eq K (coordinates n).symm.injective
  rw [he] at hmp
  exact (hf.memLp_compact (Set.subset_univ _) (hK.image (coordinates n).symm.continuous)).comp_measurePreserving hmp

def AEPeriodic {n : ℕ} (f : Space n → ℂ) : Prop :=
  ∀ k : Fin (2*n) → ℤ,
    (fun x ↦ f (x+(coordinates n).symm (fun i ↦ (k i : ℝ)))) =ᵐ[volume] f

theorem aePeriodic_real_coordinates {n : ℕ} {f : Space n → ℂ} (hf : AEPeriodic f) :
    TorusL2.AEPeriodic (f ∘ (coordinates n).symm) := by
  intro k
  have h := (hf k).comp_tendsto (coordinates_symm_measurePreserving n).quasiMeasurePreserving.tendsto_ae
  simpa only [Function.comp_def,map_add] using h

theorem lift_ae_eq {n : ℕ} {f g : TorusL2.Torus (2*n) → ℂ}
    (h : f =ᵐ[TorusL2.haar (2*n)] g) : lift f =ᵐ[volume] lift g :=
  (TorusL2.lift_ae_eq h).comp_tendsto (coordinates_measurePreserving n).quasiMeasurePreserving.tendsto_ae

theorem exists_torusL2_of_aePeriodic {n : ℕ} {f : Space n → ℂ}
    (hf : LocalLp.On f 2 volume univ) (hp : AEPeriodic f) :
    ∃ u : TorusL2.Space (2*n),lift (u : TorusL2.Torus (2*n) → ℂ) =ᵐ[volume] f := by
  obtain ⟨u,hu⟩ := TorusL2.exists_torusLp_of_aePeriodic (localLp_real_coordinates hf)
    (aePeriodic_real_coordinates hp)
  refine ⟨u,?_⟩
  have h := hu.comp_tendsto (coordinates_measurePreserving n).quasiMeasurePreserving.tendsto_ae
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply,lift,
    quotient_apply,TorusL2.lift] using! h

theorem latticeVector_real_coordinates {n : ℕ} (k : Fin (2*n) → ℤ) :
    (coordinates n).symm (fun i ↦ (k i : ℝ))=
      latticeVector (fun j ↦ k (indexEquiv n ⟨j,0⟩)) (fun j ↦ k (indexEquiv n ⟨j,1⟩)) := by
  apply (coordinates n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  obtain ⟨⟨j,a⟩,rfl⟩ := (indexEquiv n).surjective i
  fin_cases a
  · change (k (indexEquiv n ⟨j,0⟩) : ℝ)=
      coordinates n (latticeVector (fun j ↦ k (indexEquiv n ⟨j,0⟩))
        (fun j ↦ k (indexEquiv n ⟨j,1⟩))) (indexEquiv n ⟨j,0⟩)
    rw [coordinates_real]
    simp [latticeVector]
  · change (k (indexEquiv n ⟨j,1⟩) : ℝ)=
      coordinates n (latticeVector (fun j ↦ k (indexEquiv n ⟨j,0⟩))
        (fun j ↦ k (indexEquiv n ⟨j,1⟩))) (indexEquiv n ⟨j,1⟩)
    rw [coordinates_imag]
    simp [latticeVector]

theorem aePeriodic_of_complex_lattice {n : ℕ} {f : Space n → ℂ}
    (hf : ∀ a b : Fin n → ℤ,(fun x ↦ f (x+latticeVector a b)) =ᵐ[volume] f) :
    AEPeriodic f := by
  intro k
  simp only [latticeVector_real_coordinates]
  exact hf _ _

end ANNS.ComplexTorus
