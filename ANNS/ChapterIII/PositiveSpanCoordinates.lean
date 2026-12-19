module

public import ANNS.ChapterIII.StrongTraceForm

/-! # ANNS III.2.103. Finite real coordinates from elements of any subset of a finite-dimensional space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

/-- The coordinate maps are extended to the whole ambient space. Thus they can be
composed directly with a smooth field, without a choice of smooth positive factors. -/
structure Coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set E) where
  Index : Type
  finite : Fintype Index
  vec : Index → E
  mem : ∀ i,vec i ∈ D
  coeff : Index → E →L[ℝ] ℝ
  expansion : ∀ z ∈ D, ∑ i,coeff i z • vec i = z

attribute [instance] Coordinates.finite

theorem coordinates_exist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : Set E) : Nonempty (Coordinates D) := by
  obtain ⟨s,hs,he,hb⟩ := exists_linearIndependent ℝ D
  let ι := (s : Type)
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex (Module.Basis.span hb)
  let b := Module.Basis.span hb
  choose L hL using fun i : ι ↦ (b.coord i).exists_extend
  refine ⟨⟨ι,inferInstance,Subtype.val,fun i ↦ hs i.property,
    fun i ↦ (L i).toContinuousLinearMap,?_⟩⟩
  intro z hz
  have hm : z ∈ Submodule.span ℝ (Set.range (Subtype.val : ι → E)) := by
    rw [Subtype.range_val,he]
    exact Submodule.subset_span hz
  let w : Submodule.span ℝ (Set.range (Subtype.val : ι → E)) := ⟨z,hm⟩
  have hf := congrArg Subtype.val (b.sum_repr w)
  rw [Submodule.coe_sum] at hf
  refine Eq.trans (Finset.sum_congr rfl ?_) hf
  intro i _
  change L i z • i.val = b.repr w i • (b i).val
  have hi : L i z = b.repr w i := DFunLike.congr_fun (hL i) w
  rw [hi]
  exact congrArg (fun a : E ↦ b.repr w i • a) (Module.Basis.coe_span_apply hb i).symm

end ANNS.ChapterIII.Bidegree.Frame
