module

public import ANNS.ChapterI.SubmersionCoordinates

/-! # Actual regular fibers and open slices, ANNS I.8.1(ii)

The domain below is the actual level set intersected with the chart source,
with its subtype topology. It is homeomorphic to an open subset of the kernel;
the inverse parameterization is the restriction of the smooth inverse chart.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ContDiff

namespace ANNS.RegularFiber

variable {E F K Q : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace K]
    [Zero F] (f : E → Q) (q : Q) (e : OpenPartialHomeomorph E (F × K))
    (he : ∀ x ∈ e.source,f x=q ↔ (e x).1=0)

def slice : Set K := {z | (0,z) ∈ e.target}

theorem isOpen_slice : IsOpen (slice e) :=
  e.open_target.preimage (continuous_const.prodMk continuous_id)

def toSlice (x : {x : E // x ∈ e.source ∧ f x=q}) : slice e :=
  ⟨(e x.1).2,by
    have h := e.map_source x.2.1
    have he₀ := (he x.1 x.2.1).mp x.2.2
    have hp : (0,(e x.1).2) = e x.1 := Prod.ext he₀.symm rfl
    exact hp.symm ▸ h⟩

def fromSlice (z : slice e) : {x : E // x ∈ e.source ∧ f x=q} :=
  ⟨e.symm (0,z.1),e.map_target z.2,
    (he _ (e.map_target z.2)).mpr (congrArg Prod.fst (e.right_inv z.2))⟩

def fiberHomeomorph : {x : E // x ∈ e.source ∧ f x=q} ≃ₜ slice e where
  toFun := toSlice f q e he
  invFun := fromSlice f q e he
  left_inv x := by
    apply Subtype.ext
    have hp : (0,(e x.1).2) = e x.1 := Prod.ext ((he x.1 x.2.1).mp x.2.2).symm rfl
    change e.symm (0,(e x.1).2) = x.1
    rw [hp]
    exact e.left_inv x.2.1
  right_inv z := by
    apply Subtype.ext
    exact congrArg Prod.snd (e.right_inv z.2)
  continuous_toFun :=
    ((e.continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ x.2.1)).snd).subtype_mk _
  continuous_invFun :=
    (e.continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_subtypeVal) (fun z ↦ z.2)).subtype_mk _

section Smooth

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (e : OpenPartialHomeomorph E (F × K))

theorem smooth_parameterization (he : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun z : K ↦ e.symm (0,z)) (slice e) :=
  he.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ hz)

theorem smooth_coordinates (he : ContDiffOn ℝ ∞ e e.source) :
    ContDiffOn ℝ ∞ (fun x ↦ (e x).2) e.source := he.snd

end Smooth

end ANNS.RegularFiber
