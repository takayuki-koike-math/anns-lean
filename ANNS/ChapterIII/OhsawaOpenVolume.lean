module

public import ANNS.ChapterIII.OhsawaMinimalSolution

/-! # ANNS III.2.192. Restriction of the actual Hermitian volume to an open submanifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

open Dolbeault
local notation "ℒ" => ScalarForms.line A
local notation "𝕙" => Ohsawa.flatLine b
open scoped Matrix
variable {K : Set X} {i j l : ℕ}
open ScalarForms (line)
open ScalarForms.Smooth (Sections coeff coeff_bar coeff_ext bar standard_metric)

open Serre
variable {Ω : Opens X}
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
variable [SigmaCompactSpace ↥Ω]
local notation "ℒΩ" => ScalarForms.line (A.openAtlas Ω)
local notation "g₀" => openMetric g Ω
local notation "h₀" => Ohsawa.flatLine (𝒪ₚ b Ω)

theorem volume_on_open_chart (z : Ω) {S : Set Ω} (hs : MeasurableSet S)
    (h : S ⊆ ((𝒪ₚ b Ω).coord z).source) :
    dV g₀ S = dV g (Subtype.val '' S) := by
  let j : Ω → X := Subtype.val
  have he : MeasurableEmbedding j := MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  have ht : j '' S ⊆ (b.coord z.val).source := by
    rintro _ ⟨x,hx,rfl⟩
    exact OnOpen.image b Ω (h hx)
  rw [dV_spec g₀ ((𝒪ₚ b Ω).admitted z) hs h,dV_spec g (b.admitted z.val) (he.measurableSet_image' hs) ht,
    patch_set _ _ hs h,patch_set _ _ (he.measurableSet_image' hs) ht,image_image]
  have eq : (fun x : Ω => b.coord z.val (j x)) = ((𝒪ₚ b Ω).coord z) :=
    funext fun x => (OnOpen.value b Ω z x).symm
  rw [eq]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (HodgeVolume.measurable_image _ hs h)] with w hw
  obtain ⟨y,hy,rfl⟩ := hw
  rw [factor,factor,baseEntries_eq,baseEntries_eq]
  rw [openMetric,open_matrix_at (b:=b) _ _ _ (h hy),OnOpen.value]

theorem open_volume (Ω : Opens X) [SigmaCompactSpace ↥Ω] :
    dV (openMetric g Ω) = (dV g).comap (Subtype.val : Ω → X) := by
  cases isEmpty_or_nonempty ↥Ω with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    let s := fun x : Ω => ((𝒪ₚ b Ω).coord x).source
    obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover s
      (fun x => ((𝒪ₚ b Ω).coord x).open_source)
      (fun x _ => mem_iUnion.mpr ⟨x,(𝒪ₚ b Ω).mem x⟩)
    let t := fun i : ℕ => s (f i)
    have ht : ∀ i, MeasurableSet (t i) :=
      fun i => ((𝒪ₚ b Ω).coord _).open_source.measurableSet
    have hm (ν : Measure Ω) : Measure.sum (fun i => ν.restrict (disjointed t i)) = ν := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed t) (MeasurableSet.disjointed ht),
        iUnion_disjointed,show ⋃ i,t i = univ from eq_univ_of_univ_subset hf,Measure.restrict_univ]
    rw [← hm (dV (openMetric g Ω)),← hm ((dV g).comap _)]
    congr 1
    funext i
    ext S hs
    have em : MeasurableEmbedding (Subtype.val : Ω → X) :=
      MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
    refine Eq.trans ?_ (em.comap_apply (dV g) (S ∩ disjointed t i)).symm
    exact volume_on_open_chart g (f i) (hs.inter (MeasurableSet.disjointed ht i))
      (inter_subset_right.trans (disjointed_subset t i))

end ANNS.ChapterIII.Ohsawa.Hartogs

