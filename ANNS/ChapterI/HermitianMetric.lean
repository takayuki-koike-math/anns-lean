module

public import ANNS.ChapterI.PartitionPullback
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Tactic

/-! # Continuous Hermitian metrics on vector bundles, ANNS I.7.34

The form is the locally finite weighted sum of standard inner products in
actual linear bundle charts. Positivity uses a positive partition weight;
continuity is proved on the total space of the fiberwise product bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle Function
open scoped BigOperators ComplexConjugate Bundle

namespace ANNS.HermitianMetric

variable {X : Type*} [TopologicalSpace X]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (E : X → Type*) [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]

def localForm (i x : X) (v w : E x) : ℂ :=
  inner ℂ ((trivializationAt F E i).linearMapAt ℂ x v)
    ((trivializationAt F E i).linearMapAt ℂ x w)

def weightedForm (ρ : PartitionOfUnity X X) (x : X) (v w : E x) : ℂ :=
  ∑ i ∈ ρ.finsupport x,ρ i x • localForm F E i x v w

theorem weightedForm_re (ρ : PartitionOfUnity X X) (x : X) (v : E x) :
    (weightedForm F E ρ x v v).re =
      ∑ i ∈ ρ.finsupport x,ρ i x *
        (inner ℂ ((trivializationAt F E i).linearMapAt ℂ x v)
          ((trivializationAt F E i).linearMapAt ℂ x v)).re := by
  simp [weightedForm,localForm]

theorem weightedForm_pos (ρ : PartitionOfUnity X X)
    (hρ : ρ.IsSubordinate (fun i ↦ (trivializationAt F E i).baseSet))
    (x : X) {v : E x} (hv : v ≠ 0) : 0 < (weightedForm F E ρ x v v).re := by
  rw [weightedForm_re]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (ρ.nonneg i x) (inner_self_nonneg (𝕜 := ℂ))
  · obtain ⟨i,hi⟩ := ρ.exists_pos (mem_univ x)
    have hxi : x ∈ (trivializationAt F E i).baseSet := hρ i (subset_closure hi.ne')
    have hne : (trivializationAt F E i).linearMapAt ℂ x v ≠ 0 := by
      rw [(trivializationAt F E i).linearMapAt_def_of_mem (R := ℂ) hxi]
      exact ((trivializationAt F E i).linearEquivAt ℂ x hxi).map_ne_zero_iff.mpr hv
    exact ⟨i,(ρ.mem_finsupport x).mpr hi.ne',mul_pos hi ((re_inner_self_pos (𝕜 := ℂ)).mpr hne)⟩

@[instance_reducible]
def weightedCore (ρ : PartitionOfUnity X X)
    (hρ : ρ.IsSubordinate (fun i ↦ (trivializationAt F E i).baseSet)) (x : X) :
    InnerProductSpace.Core ℂ (E x) where
  inner := weightedForm F E ρ x
  conj_inner_symm v w := by simp [weightedForm,localForm,inner_conj_symm]
  re_inner_nonneg v := by
    change 0 ≤ (weightedForm F E ρ x v v).re
    rw [weightedForm_re]
    exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (ρ.nonneg i x) (inner_self_nonneg (𝕜 := ℂ)))
  add_left u v w := by
    simp [weightedForm,localForm,map_add,inner_add_left,smul_add,Finset.sum_add_distrib]
  smul_left v w r := by
    simp [weightedForm,localForm,map_smul,inner_smul_left,Finset.mul_sum,mul_left_comm]
  definite v h := by
    by_contra hv
    have hp := weightedForm_pos F E ρ hρ x hv
    rw [h] at hp
    exact (lt_irrefl 0) hp

theorem localForm_continuousOn (i : X) :
    ContinuousOn (fun z : TotalSpace (F × F) (E ×ᵇ E) ↦
      localForm F E i z.proj z.snd.1 z.snd.2)
      (TotalSpace.proj ⁻¹' (trivializationAt F E i).baseSet) := by
  let e := trivializationAt F E i
  have hd := (FiberBundle.Prod.isInducing_diag F E F E).continuous
  have h₁ : ContinuousOn (fun z : TotalSpace (F × F) (E ×ᵇ E) ↦
      (e ⟨z.proj,z.snd.1⟩).2) (TotalSpace.proj ⁻¹' e.baseSet) :=
    (e.continuousOn.comp hd.fst.continuousOn (fun _ hz ↦ e.mem_source.mpr hz)).snd
  have h₂ : ContinuousOn (fun z : TotalSpace (F × F) (E ×ᵇ E) ↦
      (e ⟨z.proj,z.snd.2⟩).2) (TotalSpace.proj ⁻¹' e.baseSet) :=
    (e.continuousOn.comp hd.snd.continuousOn (fun _ hz ↦ e.mem_source.mpr hz)).snd
  apply (h₁.inner h₂).congr
  intro z hz
  simp only [localForm,(trivializationAt F E i).coe_linearMapAt_of_mem (R := ℂ) hz,e]

theorem weightedForm_continuous (ρ : PartitionOfUnity X X)
    (hρ : ρ.IsSubordinate (fun i ↦ (trivializationAt F E i).baseSet)) :
    Continuous (fun z : TotalSpace (F × F) (E ×ᵇ E) ↦
      weightedForm F E ρ z.proj z.snd.1 z.snd.2) := by
  let b : C(TotalSpace (F × F) (E ×ᵇ E),X) :=
    ⟨TotalSpace.proj,FiberBundle.continuous_proj (F := F × F) (E := E ×ᵇ E)⟩
  let σ := ANNS.PartitionPullback.pullback ρ b
  have hσ := ANNS.PartitionPullback.subordinate ρ b hρ
  have hc := hσ.continuous_finsum_smul
    (fun i ↦ (trivializationAt F E i).open_baseSet.preimage b.continuous)
    (fun i ↦ localForm_continuousOn F E i)
  apply hc.congr
  intro z
  exact (ρ.sum_finsupport_smul_eq_finsum
    (fun i _ ↦ localForm F E i z.proj z.snd.1 z.snd.2)).symm

/-- A positive-definite Hermitian form on every fiber, continuous in the actual bundle topology. -/
structure ContinuousMetric where
  form : ∀ x,InnerProductSpace.Core ℂ (E x)
  continuous_form : Continuous (fun z : TotalSpace (F × F) (E ×ᵇ E) ↦
    (form z.proj).inner z.snd.1 z.snd.2)

/-- I.7.34: every complex vector bundle over a paracompact Hausdorff base has a Hermitian metric. -/
theorem exists_continuousMetric [ParacompactSpace X] [T2Space X] :
    Nonempty (ContinuousMetric F E) := by
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i ↦ (trivializationAt F E i).baseSet)
    (fun i ↦ (trivializationAt F E i).open_baseSet)
    (show univ ⊆ ⋃ i,(trivializationAt F E i).baseSet from
      fun x _ ↦ mem_iUnion.mpr ⟨x,FiberBundle.mem_baseSet_trivializationAt' x⟩)
  exact ⟨⟨weightedCore F E ρ hρ,weightedForm_continuous F E ρ hρ⟩⟩

end ANNS.HermitianMetric
