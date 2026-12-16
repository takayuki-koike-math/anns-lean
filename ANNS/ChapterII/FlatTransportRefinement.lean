module

public import ANNS.ChapterII.FlatTransportAlong

/-! # ANNS II.3.65, II.3.73, II.3.83. An arbitrary refinement and a parallel gauge transformation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules FlatMaps
open Filter Topology
open scoped ContDiff Manifold

variable {J L R B : Type} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B} {f : N → M}

variable (hc : c.IsFlat) (S : c.Refinement L)

include hc in
theorem refinedFlat : S.cocycle.IsFlat := by
  intro a b
  let g : ↥(S.V a ∩ S.V b) → ↥(c.U (S.index a) ∩ c.U (S.index b)) :=
    fun y ↦ ⟨y.1, S.subset a y.2.1, S.subset b y.2.2⟩
  exact (hc (S.index a) (S.index b)).comp_continuous
    (show Continuous g from continuous_subtypeVal.subtype_mk _)

def refined : Charts c S.cocycle id L where
  V a := ⟨S.V a,S.isOpen_V a⟩
  covers := S.cover
  source := S.index
  target := id
  left a _ h := S.subset a h
  right _ _ h := h
  matrix _ _ := 1
  locally _ _ _ := Eventually.of_forall (fun _ ↦ rfl)
  compat a b x _ _ := by
    rw [one_mul,mul_one]
    rfl

def refinement : Along c S.cocycle id :=
  (refined S).along hc (refinedFlat hc S) continuous_id

theorem refinement_eq (a : L) {y : M} (ha : y ∈ S.V a) :
    change c S.cocycle id (refinement hc S).val (S.index a) a y = 1 :=
  (refined S).along_matrix hc (refinedFlat hc S) continuous_id a ha

variable (ψ : J → M → B)
    (hψ : ∀ i, IsLocallyConstant (fun y : c.U i ↦ ψ i y))

include hψ in
theorem isContinuous : ∀ i, ContinuousOn (ψ i) (c.U i) :=
  fun i ↦ continuousOn_iff_continuous_domRestrict.mpr (hψ i).continuous

variable [IsTopologicalGroup B]

include hc in
theorem gaugeFlat : (c.gauge ψ (isContinuous ψ hψ)).IsFlat := by
  intro i j
  let s := c.U i ∩ c.U j
  have hi := (hψ i).comp_continuous (show Continuous (fun y : s ↦
    (⟨y.1,y.2.1⟩ : c.U i)) from continuous_subtypeVal.subtype_mk _)
  have hj := (hψ j).comp_continuous (show Continuous (fun y : s ↦
    (⟨y.1,y.2.2⟩ : c.U j)) from continuous_subtypeVal.subtype_mk _)
  exact (hi.mul (hc i j)).mul hj.inv

def gauged : Charts c (c.gauge ψ (isContinuous ψ hψ)) id J where
  V a := ⟨c.U a,c.isOpen_U a⟩
  covers := c.cover
  source := id
  target := id
  left _ _ h := h
  right _ _ h := h
  matrix := ψ
  locally a y h := by
    rw [← map_nhds_subtypeVal_eq_nhds (show y ∈ c.U a from h) ((c.isOpen_U a).mem_nhds h)]
    exact (hψ a).eventually_eq ⟨y,h⟩
  compat a b x _ _ := by
    change ψ a x * c.transition a b x = ψ a x * c.transition a b x * (ψ b x)⁻¹ * ψ b x
    rw [mul_assoc (ψ a x * _),inv_mul_cancel,mul_one]

def gauge : Along c (c.gauge ψ (isContinuous ψ hψ)) id :=
  (gauged ψ hψ).along hc (gaugeFlat hc ψ hψ) continuous_id

theorem gauge_eq (i : J) {y : M} (hi : y ∈ c.U i) :
    change c (c.gauge ψ (isContinuous ψ hψ)) id (gauge hc ψ hψ).val i i y = ψ i y :=
  (gauged ψ hψ).along_matrix hc (gaugeFlat hc ψ hψ) continuous_id i hi

end ANNS.ChapterII.LocalDeRham.Change
