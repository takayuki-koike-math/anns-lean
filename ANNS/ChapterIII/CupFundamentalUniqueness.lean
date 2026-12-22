module

public import ANNS.ChapterIII.CupUnconditional

/-! # Uniqueness of the normalized top integral class -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace LocalChains
open ChartedSubdivision SubcomplexChains

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

/-- In degree zero the local augmentation determines the class. -/
theorem zero_point (e : 2*n = 0) {z w : C A 0} {x : M}
    (hz : NormalAt g x z) (hw : NormalAt g x w) : z-w ∈ nullRel A {x} 0 := by
  let U : Set M := {x}
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  have h := convex_vanish a (singleton_subset_iff.mpr ha)
    (by rw [image_singleton]; exact convex_singleton _) 0
  have cut (v : C A 0) : ∃ t ∈ loc A U 0, v-t ∈ nullRel A U 0 := by
    obtain ⟨t,ht,u,hu,he⟩ := ConvexCover.split_zero v
      (show v ∈ loc A (U ∪ Uᶜ) 0 by rw [union_compl_self]; exact loc_all v)
    exact ⟨t,ht,off_null (by rwa [he,add_sub_cancel_left])⟩
  obtain ⟨t,ht,et⟩ := cut z
  obtain ⟨u,hu,eu⟩ := cut w
  have h₁ := normal_congr g e hz (show t-z ∈ nullRel A U 0 by
    rw [← neg_sub]; exact Submodule.neg_mem _ et)
  have h₂ := normal_congr g e hw (show u-w ∈ nullRel A U 0 by
    rw [← neg_sub]; exact Submodule.neg_mem _ eu)
  have hn (v : C A 0) (hv : v ∈ loc A U 0) (he : aug A 0 v = 0) :
      v ∈ nullRel A U 0 := by
    obtain ⟨b,_,rfl⟩ := h _ hv (reduced_zero he)
    exact d_null _
  have hr : aug A 0 u + -(aug A 0 t) = 0 := by
    apply normal_relation g e h₁ h₂
    apply hn
    · exact Submodule.add_mem _ (loc_zsmul _ ht) (loc_zsmul _ hu)
    · rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]
      ring
  have ht' := hn _ (Submodule.sub_mem _ ht hu) (by rw [map_sub]; omega)
  rw [show z-w = (z-t)+(t-u)-(w-u) by abel]
  exact Submodule.sub_mem _ (Submodule.add_mem _ et ht') eu

theorem normalized_unique (e : 2*n = p) {z w : C A p}
    (hz : NoBoundary z) (hw : NoBoundary w)
    (hi : ∀ α : ScalarForm A,Hodge.integral g α = periodEv p α z)
    (hj : ∀ α : ScalarForm A,Hodge.integral g α = periodEv p α w) :
    ∃ v : C A (p+1),d p v = z-w := by
  have he : z-w ∈ nullRel A univ p := by
    apply detect_points b e isCompact_univ
    intro x _
    have h₁ : NormalAt g x z := ⟨univ,isOpen_univ,trivial,fun α _ => hi α⟩
    have h₂ : NormalAt g x w := ⟨univ,isOpen_univ,trivial,fun α _ => hj α⟩
    cases p with
    | zero => exact zero_point g e h₁ h₂
    | succ p =>
      exact normal_unique g e (rel_iff.mpr (by rw [hz p rfl]; exact zero_mem _))
        (rel_iff.mpr (by rw [hw p rfl]; exact zero_mem _)) h₁ h₂
  obtain ⟨v,hv⟩ := null_iff.mp he
  rw [compl_univ] at hv
  exact ⟨v,(sub_eq_zero.mp (loc_empty hv)).symm⟩

end LocalChains

open LocalChains ChartedSubdivision SubcomplexChains
variable [T2Space M] [CompactSpace M] {b : A.Pure n}

namespace IntegralCycle

theorem homologous (R S : IntegralCycle b) :
    ∃ v : C A (2*n+1),d (2*n) v = R.z-S.z := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  exact normalized_unique g rfl R.closed S.closed (R.integral g) (S.integral g)

theorem singular_homologous (R S : IntegralCycle b) :
    ∃ v : Chain (singular M) (2*n+1),
      ((integerComplex (singular M)).d (2*n+1) (2*n)).hom v =
      singularChain R.z - singularChain S.z := by
  obtain ⟨v,hv⟩ := R.homologous S
  refine ⟨((inclusion (charted A)).f _).hom v,?_⟩
  unfold LocalChains.d at hv
  rw [← inclusion_boundary,hv,map_sub]
  rfl

theorem value_independent (R S : IntegralCycle b) : R.value = S.value := by
  obtain ⟨v,hv⟩ := R.singular_homologous S
  apply LinearMap.ext
  intro z
  rw [value,value,LinearMap.comp_apply,LinearMap.comp_apply]
  generalize (singIso M (2*n)).symm.toLinearMap z = w
  obtain ⟨a,rfl⟩ := (B (singular M) ℤ _).mkQ_surjective w
  exact eq_on_cycles v hv a

end IntegralCycle

theorem integralDegree_eq_cells (b : A.Pure n) {T : Type} [Fintype T]
    (R : OrientedCells A (2*n) Y T) : integralDegree b = R.fundamentalValue := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  let S := IntegralCycle.ofIntegral g R.paired.cycle R.paired.closed
    (fun α => (R.fundamental_integral g α).trans (R.paired.eval_period α).symm)
  refine ((integralCycle b).value_independent S).trans ?_
  have hh : singularChain S.z = R.singularChain := R.paired.to_ordinary
  unfold IntegralCycle.value OrientedCells.fundamentalValue
  congr 1
  exact congrArg (fun y : {v : Chain (singular M) (2*n) // NoBoundary v} =>
    evaluate ℤ y.val y.property)
      (show (⟨_,singularClosed S.closed⟩ : {v : Chain (singular M) (2*n) // NoBoundary v}) =
        ⟨_,R.singularClosed⟩ from Subtype.ext hh)

end ANNS.ChapterIII.IntersectionCup
