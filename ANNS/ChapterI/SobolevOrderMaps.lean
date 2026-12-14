module

public import ANNS.ChapterI.SobolevNormFormula
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-! # Actual maps between the completed Sobolev spaces

For the fixed atlas and square partition, deleting higher-order jets is a
contraction. It extends to the Hilbert completions, has dense range and obeys
the identity and composition laws. Injectivity on completions requires the
weak-derivative comparison and is deliberately not inferred from density.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Bundle MeasureTheory Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

def sobolevIndexUp {k l : ℕ} (hkl : k ≤ l) (z : C.SobolevJetIndex P k) :
    C.SobolevJetIndex P l :=
  (z.1,z.2.1,⟨⟨z.2.2.1.val,lt_of_lt_of_le z.2.2.1.isLt (Nat.add_le_add_right hkl 1)⟩,z.2.2.2⟩)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem sobolevIndexUp_injective {k l : ℕ} (hkl : k ≤ l) :
    Injective (C.sobolevIndexUp P hkl) := by
  rintro ⟨i,a,⟨m,α⟩⟩ ⟨j,b,⟨q,β⟩⟩ h
  have hi : i=j := congrArg Prod.fst h
  have ha : a=b := congrArg (fun z ↦ z.2.1) h
  have hm : m=q := Fin.ext (congrArg (fun z ↦ z.2.2.1.val) h)
  subst j
  subst b
  subst q
  have hα : α=β := by
    have H := congrArg (fun z ↦ z.2.2.2.val) h
    exact Subtype.ext H
  subst β
  rfl

theorem sobolevJet_norm_mono {k l : ℕ} (hkl : k ≤ l) (f : C.compatible) :
    ‖C.sobolevJetLM P k f‖ ≤ ‖C.sobolevJetLM P l f‖ := by
  classical
  have hsum : ∑ z : C.SobolevJetIndex P k,‖C.sobolevJetLM P k f z‖^2 ≤
      ∑ z : C.SobolevJetIndex P l,‖C.sobolevJetLM P l f z‖^2 := by
    calc
      _=∑ z ∈ Finset.univ.image (C.sobolevIndexUp P hkl),‖C.sobolevJetLM P l f z‖^2 := by
        rw [Finset.sum_image (fun x _ y _ h ↦ C.sobolevIndexUp_injective P hkl h)]
        rfl
      _≤_ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ sq_nonneg _)
  rw [← PiLp.norm_sq_eq_of_L2,← PiLp.norm_sq_eq_of_L2] at hsum
  nlinarith [norm_nonneg (C.sobolevJetLM P k f),norm_nonneg (C.sobolevJetLM P l f)]

theorem sobolev_norm_mono {k l : ℕ} (hkl : k ≤ l) (f : C.compatible) :
    ‖C.sobolevInclusion P k f‖ ≤ ‖C.sobolevInclusion P l f‖ := by
  rw [C.sobolev_norm_eq P k,C.sobolev_norm_eq P l]
  exact C.sobolevJet_norm_mono P hkl f

def sobolevSectionEquiv (k : ℕ) : C.compatible ≃ₗ[ℂ] C.SobolevPreHilbert P k :=
  LinearEquiv.ofBijective (C.sobolevSection P k) (C.sobolevSection_bijective P k)

def sobolevLowerPre {k l : ℕ} (hkl : k ≤ l) :
    C.SobolevPreHilbert P l →L[ℂ] C.SobolevPreHilbert P k :=
  ((C.sobolevSection P k).comp (C.sobolevSectionEquiv P l).symm.toLinearMap).mkContinuous 1 (by
    intro f
    obtain ⟨s,rfl⟩ := (C.sobolevSectionEquiv P l).surjective f
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,one_mul]
    change ‖C.sobolevJetLM P k s‖ ≤ ‖C.sobolevJetLM P l s‖
    exact C.sobolevJet_norm_mono P hkl s)

def sobolevLower {k l : ℕ} (hkl : k ≤ l) : C.SobolevSpace P l →L[ℂ] C.SobolevSpace P k :=
  (C.sobolevLowerPre P hkl).completion

theorem sobolevLower_inclusion {k l : ℕ} (hkl : k ≤ l) (f : C.compatible) :
    C.sobolevLower P hkl (C.sobolevInclusion P l f)=C.sobolevInclusion P k f := by
  change (C.sobolevLowerPre P hkl).completion ↑(C.sobolevSection P l f)=↑(C.sobolevSection P k f)
  rw [ContinuousLinearMap.completion_apply_coe]
  congr 1
  change C.sobolevSection P k ((C.sobolevSectionEquiv P l).symm (C.sobolevSectionEquiv P l f))=_
  rw [LinearEquiv.symm_apply_apply]

theorem sobolevLower_norm_le {k l : ℕ} (hkl : k ≤ l) (f : C.SobolevSpace P l) :
    ‖C.sobolevLower P hkl f‖ ≤ ‖f‖ := by
  refine (C.sobolevInclusion_dense P l).induction ?_ (isClosed_le (by fun_prop) continuous_norm) f
  rintro _ ⟨s,rfl⟩
  rw [C.sobolevLower_inclusion P hkl]
  exact C.sobolev_norm_mono P hkl s

theorem sobolevLower_dense {k l : ℕ} (hkl : k ≤ l) : DenseRange (C.sobolevLower P hkl) :=
  (C.sobolevInclusion_dense P k).mono (by
    rintro _ ⟨f,rfl⟩
    exact ⟨C.sobolevInclusion P l f,C.sobolevLower_inclusion P hkl f⟩)

theorem sobolevLower_self (k : ℕ) : C.sobolevLower P (le_refl k)=ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P k).induction ?_ ?_ f
  · rintro _ ⟨s,rfl⟩
    exact C.sobolevLower_inclusion P (le_refl k) s
  · exact isClosed_eq (by fun_prop) (by fun_prop)

theorem sobolevLower_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (C.sobolevLower P hkl).comp (C.sobolevLower P hlm)=C.sobolevLower P (hkl.trans hlm) := by
  apply ContinuousLinearMap.ext
  intro f
  refine (C.sobolevInclusion_dense P m).induction ?_ ?_ f
  · rintro _ ⟨s,rfl⟩
    simp only [ContinuousLinearMap.comp_apply,sobolevLower_inclusion]
  · exact isClosed_eq (by fun_prop) (by fun_prop)

end ANNS.SmoothBundle.CoordinateCover
