module

public import ANNS.ChapterIII.OhsawaPowerSolution

/-! # ANNS III.2.194. Square-integrable forms of any rank are determined by their associated currents. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2670000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open LocalDolbeault DisplayProbe Positivity
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)] {P : Presentation A V r}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)

theorem coefficient_separates (a : P.Inside ⊤) (z : a.val.domain)
    {u v : Fibre g h p q (a.val.e.symm z)}
    (he : ∀ i : Slot a.val.dim r p q,coefficientAt g h a i z u = coefficientAt g h a i z v) :
    u = v := by
  obtain ⟨u,rfl⟩ := atFibre_onto g h p q _ u
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q _ v
  have hr : readAt p q a z u = readAt p q a z v := by
    simp only [coefficientAt_apply] at he
    exact (expand_test a z u).symm.trans
      ((congrArg vector (funext he)).trans (expand_test a z v))
  rwa [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,atFibre_ker,LinearMap.mem_ker,
    map_sub,sub_eq_zero]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {u v : L2Forms g h p q}

theorem describes_slot (a : P.Inside ⊤) (i : Slot a.val.dim r p q) (u : L2Forms g h p q) :
    MeasureCoefficients.Represents a.val.domain MeasureTheory.volume
      (readCoeff (M:=Current a.val.domain) i.2.1 i.2.2 ((asDistribution g h p q u).val a i.1))
      (fieldCoeff g h a (sectionOf g h u) i) := by
  change MeasureCoefficients.Represents _ _
    (readCoeff (M:=Current a.val.domain) i.2.1 i.2.2 (l2Column g h a u i.1)) _
  have hu := sectionOf_rep g h u
  rw [l2Column,Bidegree.read_write,coordinateDistr_apply g h a i hu]
  exact ⟨hu.coefficient_L1 g h a i,hu.coeffDistribution_apply g h a i⟩

theorem distribution_on (he : asDistribution g h p q u = asDistribution g h p q v)
    (a : P.Inside ⊤) :
    ∀ᵐ x ∂(dV g).restrict (a.val.base : Set X), sectionOf g h u x = sectionOf g h v x := by
  have e (i : Slot a.val.dim r p q) : fieldCoeff g h a (sectionOf g h u) i
      =ᵐ[MeasureTheory.volume.restrict (a.val.domain : Set _)] fieldCoeff g h a (sectionOf g h v) i := by
    have hu := describes_slot g h a i u
    rw [he] at hu
    exact hu.unique (describes_slot g h a i v)
  have hf := (a.val.e.continuousOn.mono (t := (a.val.base : Set X))
    (fun _ hx => a.val.source hx)).aemeasurable (μ := dV g) a.val.base.isOpen.measurableSet
  have hm : ((dV g).restrict (a.val.base : Set X)).map a.val.e =
      (HodgeVolume.weighted g a.val.e).restrict (a.val.domain : Set _) := by
    rw [volume_on_display] at hf ⊢
    have he : (a.val.domain : Set (H a.val.dim)) ⊆ a.val.e.target := fun _ hz => hz.1
    have hh := (a.val.e.continuousOn_symm.mono he).aemeasurable
      (μ:=HodgeVolume.weighted g a.val.e) a.val.domain.isOpen.measurableSet
    rw [AEMeasurable.map_map_of_aemeasurable hf hh]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem a.val.domain.isOpen.measurableSet] with z hz
    exact a.val.e.right_inv hz.1
  have ac : ((dV g).restrict (a.val.base : Set X)).map a.val.e ≪
      MeasureTheory.volume.restrict (a.val.domain : Set _) := by
    rw [hm]
    exact (withDensity_absolutelyContinuous _ _).restrict _
  suffices t : ∀ᵐ z ∂MeasureTheory.volume.restrict (a.val.domain : Set _),
      sectionOf g h u (a.val.e.symm z) = sectionOf g h v (a.val.e.symm z) by
    filter_upwards [ae_of_ae_map hf (ac.ae_le t),ae_restrict_mem a.val.base.isOpen.measurableSet]
      with x hx hx'
    exact Eq.mp (congrArg (fun y => sectionOf g h u y = sectionOf g h v y)
      (a.val.e.left_inv (a.val.source hx'))) hx
  filter_upwards [ae_restrict_mem a.val.domain.isOpen.measurableSet,ae_all_iff.mpr e] with z hz f
  exact coefficient_separates g h a ⟨z,hz⟩ fun i =>
    (fieldCoeff_in g h a _ i ⟨z,hz⟩).symm.trans
      ((f i).trans (fieldCoeff_in g h a _ i ⟨z,hz⟩))

theorem distribution_injective (p q : ℕ) : Injective (asDistribution g h p q) := by
  intro u v e
  apply (represents_eq_iff g h (sectionOf_rep g h u) (sectionOf_rep g h v)).mpr
  apply ae_of_neighborhoods
  intro x
  obtain ⟨a,ha⟩ := inside P (U:=⊤) (show x ∈ (⊤ : Opens X) from trivial)
  exact ⟨_,a.val.base.isOpen.mem_nhds ha,
    (ae_restrict_iff' a.val.base.isOpen.measurableSet).mp (distribution_on g h e a)⟩

end ANNS.ChapterIII.Ohsawa




