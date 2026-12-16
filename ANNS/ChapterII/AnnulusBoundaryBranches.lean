module

public import ANNS.ChapterII.AnnulusBoundarySequence
public import ANNS.ChapterII.TransitionEdges

/-! # Exercise II.2. The Čech representative is the derived boundary of II.3.80 -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext

variable {ι : Type} {U : ι → Opens base}

/-- Every global holomorphic unit admits an actual cover by normalised holomorphic
logarithms. Their coboundary is integral and represents the derived boundary. -/
theorem holomorphic_branches (f : HU) :
    ∃ (V : base → Opens base) (hv : iSup V = ⊤) (b : A additive.sheaf V 0)
      (a : A (GX base ℤ) V 1) (ha : d (GX base ℤ) V 1 a = 0),
      cm V exponential 0 b = augmentation units.sheaf V f ∧
      cm V inclusion 1 a = d additive.sheaf V 0 b ∧
      kappa (GX base ℤ) 1 hv (cl a ha) = delta f := by
  have := exponential_epi
  obtain ⟨V,hv,b,hb⟩ := lift_section exponential f
  obtain ⟨a,ha,he⟩ := shift_up sequence_exact b (by
    change d units.sheaf V 0 (cm V exponential 0 b) = 0
    rw [hb]
    exact augmentation_closed _ _ _)
  exact ⟨V,hv,b,a,ha,hb,he.symm,boundary_on_sections sequence_exact hv f b hb a ha he.symm⟩

abbrev CS := ExponentialSequence.scalars base
abbrev CT := ExponentialSequence.units base

/-- Conversely, every integral cocycle on every cover arises from a global
continuous unit. The acyclicity proof uses the actual partition of unity. -/
theorem continuous_branches (hu : iSup U = ⊤) (a : A (GX base ℤ) U 1)
    (ha : d (GX base ℤ) U 1 a = 0) :
    ∃ (f : CU) (b : A CS U 0),
      cm U (ExponentialSequence.exponential base) 0 b = augmentation CT U f ∧
      cm U (ExponentialSequence.incl base) 1 a = d CS U 0 b ∧
      kappa (GX base ℤ) 1 hu (cl a ha) = deltaC f := by
  let r := ExponentialSequence.incl base
  have hr : d CS U 1 (cm U r 1 a) = 0 := by rw [d_cm,ha,map_zero]
  obtain ⟨b,hb⟩ := (cl_zero_iff _ hr).mp
    (ExponentialSequence.cech_vanish hu (cl _ hr))
  have hc : d CT U 0 (cm U (ExponentialSequence.exponential base) 0 b) = 0 :=
    shift_closed (T := ExponentialSequence.sequence base) b a hb
  obtain ⟨f,hf⟩ := (gluing CT U hu _ hc).exists
  exact ⟨f,b,hf.symm,hb.symm,boundary_on_sections (ExponentialSequence.sequence_exact base)
    hu f b hf.symm a ha hb.symm⟩

def branch (b : A CS U 0) (i : ι) (x : base) : ℂ :=
  ExponentialSequence.ev b (fun _ ↦ i) x

theorem branch_continuous (b : A CS U 0) (i : ι) (x : base) (hx : x ∈ U i) :
    ContinuousAt (branch b i) x :=
  ExponentialSequence.ev_continuous b _ (fun _ ↦ hx)

theorem branch_exp (f : CU) (b : A CS U 0)
    (hf : cm U (ExponentialSequence.exponential base) 0 b = augmentation CT U f)
    (i : ι) (x : base) (hx : x ∈ U i) :
    Exp (branch b i x) = (f.val ⟨x,trivial⟩).toMul := by
  let t : Fin 1 → ι := fun _ ↦ i
  have h : x ∈ meet U t := fun _ ↦ hx
  unfold branch
  rw [ExponentialSequence.ev_of_mem _ _ h]
  exact congrArg (fun g : S CT.obj (meet U t) ↦ (g.val ⟨x,h⟩).toMul) (congrFun hf t)

theorem branch_jump (a : A (GX base ℤ) U 1) (b : A CS U 0)
    (he : cm U (ExponentialSequence.incl base) 1 a = d CS U 0 b)
    (i j : ι) (x : base) (hi : x ∈ U i) (hj : x ∈ U j) :
    ((Transition.value (G := ℤ) a i j x : ℤ) : ℂ) = branch b j x - branch b i x := by
  have hx : x ∈ meet U ![i,j] := by intro k; fin_cases k <;> assumption
  have hh := ExponentialSequence.ev_diff b ![i,j] x hx
  rw [← he,ExponentialSequence.ev_of_mem _ _ hx,Fin.sum_univ_two] at hh
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul] at hh
  have h0 : ![i,j] ∘ (0 : Fin 2).succAbove = (fun _ : Fin 1 ↦ j) := by ext k; fin_cases k; rfl
  have h1 : ![i,j] ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 ↦ i) := by ext k; fin_cases k; rfl
  rw [h0,h1] at hh
  rw [Transition.value,dite_eq_left hx,sub_eq_add_neg]
  exact hh

end ANNS.ChapterII.AnnularExponential
