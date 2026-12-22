module

public import ANNS.ChapterIII.CupChartedSubdivision

/-! # The integral cup comparison on an arbitrary charted diagram -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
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

variable {K : Type} {f : K → Factor A} {X : SSet.{0}}

theorem FaceMap.pull_cast (u : FaceMap Y X) (z : Cohomology X ℤ p) :
    u.pull ℂ p (coefficientCohomology X (additive (Int.castRingHom ℂ)) p z) =
      coefficientCohomology Y (additive (Int.castRingHom ℂ)) p (u.pull ℤ p z) := by
  obtain ⟨a,rfl⟩ := (B X ℤ p).mkQ_surjective z
  rfl

def faceInclusion (j : X ⟶ Y) : FaceMap X Y where
  app s := j.app _ s
  face s i := congrArg (fun k => k s) (j.naturality (SimplexCategory.δ i).op)

theorem pull_inclusion {F : Type} [Ring F] (j : X ⟶ Y) (z : Cohomology Y F p) :
    cohomologyPullback F j p z = (faceInclusion j).pull F p z := by
  obtain ⟨a,rfl⟩ := (B Y F p).mkQ_surjective z
  rfl

namespace Diagram
variable (D : Diagram A Y) (c : D.Charted)

/-- Closed scalar forms give cocycles independently of all log covers. -/
def closedPeriods (c : D.Charted) (p : ℕ) (η : ScalarForm A) (hd : ClosedTest η) :
    Z Y ℂ p := by
  refine ⟨D.periods p η,?_⟩
  change differential Y ℂ p (D.periods p η) = 0
  funext s
  obtain ⟨a,ha⟩ := c s
  rw [← D.stokes s ⟨a,le_top⟩ ha,D.periods_eq s ⟨a,le_top⟩ ha]
  have h : η.exterior.val ⟨a,le_top⟩ = 0 := hd a
  rw [h]
  have hz := localIntegral_sub ((D.smooth s).display a ha) 0 0
  simpa only [sub_self,Pi.zero_apply] using hz

theorem lift_periods_eq (η : ScalarForm A) (s : Y _⦋p⦌) :
    (ChartedSubdivision.diagram A).periods p η ((ChartedSubdivision.lift D c).app s) =
      D.periods p η s := by
  obtain ⟨a,ha⟩ := c s
  have he := ChartedSubdivision.lift_eq D c s
  have hh : Fits ((ChartedSubdivision.diagram A).param ((ChartedSubdivision.lift D c).app s))
      a.base := by
    intro x hx
    rw [he hx]
    exact ha hx
  rw [periods_eq _ _ ⟨a,le_top⟩ hh,periods_eq _ _ ⟨a,le_top⟩ ha]
  exact localIntegral_eqOn (fun _ hx => congrArg a.e (he hx)) _

end Diagram

variable [T2Space M] [CompactSpace M] (h : IsComplexSpace A.object)

def singularClass (h : IsComplexSpace A.object) (v : Factor A) :
    Cohomology (singular M) ℤ 2 := (singIso M 2).symm (ordinaryC1 h v.obj)

namespace ChartedSubdivision

/-- The ordinary Chern cup class, restricted to a charted simplex. -/
theorem charted_class [Finite K] (f : K → Factor A) (ks : List K) :
    proj (Space A) ℂ _ ((diagram A).closedPeriods (charted_diagram A) (2*ks.length)
      (ChernProduct.product (ks.map f)) (product_closed _)) =
    coefficientCohomology (Space A) (additive (Int.castRingHom ℂ)) _
      (cohomologyPullback ℤ (charted A).ι _ (cupProduct (singularClass h ∘ f) ks)) := by
  obtain ⟨E,he⟩ := family f
  obtain ⟨V,l,ho,hc,d⟩ := subordinate A _ (common_total E)
  let D := restricted A V
  have c : D.Charted := restricted_charted A V
  apply (restrict_bijective A V ho hc _).injective
  rw [← coefficientCohomology_pullback]
  obtain ⟨w,hw,hw'⟩ := D.integral_class c d ks
  refine Eq.trans (b := proj _ ℂ _ w) ?_ (hw'.trans ?_)
  · rw [pull_inclusion,FaceMap.pull_proj]
    exact congrArg (proj _ ℂ _) (Subtype.ext hw.symm)
  · apply congrArg (coefficientCohomology _ _ _)
    have ee : (fun k => (D.ordinary c).pull ℤ 2 ((singularClass h ∘ f) k)) =
        D.classOne c d := funext fun k => ordinaryC1_pull h c d k (he k)
    rw [← ee,← FaceMap.pull_product (D.ordinary c) (singularClass h ∘ f)]
    have H (z : Cohomology (singular M) ℤ (2*ks.length)) :
        (D.ordinary c).pull ℤ _ z =
          cohomologyPullback ℤ (small A V).ι _ (cohomologyPullback ℤ (charted A).ι _ z) := by
      rw [pull_inclusion,pull_inclusion]
      obtain ⟨a,rfl⟩ := (B (singular M) ℤ _).mkQ_surjective z
      have eh (s : (small A V : SSet) _⦋2*ks.length⦌) :
          (D.ordinary c).app s = s.val.val := by
        apply ULift.ext
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        exact fun x => ((realize s.val).choose_spec.2.2 x).symm
      rw [FaceMap.pull_proj,FaceMap.pull_proj,FaceMap.pull_proj]
      apply congrArg (proj _ ℤ _)
      exact Subtype.ext (funext fun s => congrArg a.val (eh s))
    exact H _

end ChartedSubdivision

namespace Diagram

variable (D : Diagram A Y) (c : D.Charted)

/-- No choice of vertex labels and no geometric subdivision of the diagram. -/
theorem ordinary_class [Finite K] (f : K → Factor A) (ks : List K) :
    proj Y ℂ _ (D.closedPeriods c (2*ks.length)
      (ChernProduct.product (ks.map f)) (product_closed _)) =
    coefficientCohomology Y (additive (Int.castRingHom ℂ)) _
      ((D.ordinary c).pull ℤ _ (cupProduct (singularClass h ∘ f) ks)) := by
  let u := ChartedSubdivision.lift D c
  have he := congrArg (u.pull ℂ _) (ChartedSubdivision.charted_class h f ks)
  rw [FaceMap.pull_proj,FaceMap.pull_cast,pull_inclusion] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply congrArg (proj _ ℂ _)
    exact Subtype.ext (funext fun s => (D.lift_periods_eq c _ s).symm)
  · apply congrArg (coefficientCohomology _ _ _)
    generalize cupProduct _ ks = z
    obtain ⟨a,rfl⟩ := (B (singular M) ℤ _).mkQ_surjective z
    rfl

/-- The period of a product over any integral cycle of charted simplices. -/
theorem ordinary_period [Finite K] (f : K → Factor A) (ks : List K)
    (z : Chain Y (2*ks.length)) (hz : NoBoundary z) :
    valueAt ℂ z (D.forms f ks) =
      (evaluate ℤ z hz ((D.ordinary c).pull ℤ _ (cupProduct (singularClass h ∘ f) ks)) : ℂ) := by
  have he := congrArg (evaluate ℂ z hz) (D.ordinary_class h c f ks)
  rw [evaluate_proj] at he
  refine he.trans ?_
  generalize (D.ordinary c).pull ℤ _ _ = v
  obtain ⟨a,rfl⟩ := (B Y ℤ _).mkQ_surjective v
  exact value_cast ℂ z a.val

theorem ordinary_period_dim [Finite K] (f : K → Factor A) (ks : List K) (e : 2*ks.length = p)
    (z : Chain Y p) (hz : NoBoundary z) :
    valueAt ℂ z (D.periods p (ChernProduct.product (ks.map f))) =
      (evaluate ℤ z hz ((D.ordinary c).pull ℤ _ (cupInDegree (singularClass h ∘ f) ks e)) : ℂ) := by
  subst p
  exact D.ordinary_period h c f ks z hz

end Diagram

variable {T : Type} [Fintype T]

section
variable [MeasurableSpace M] [BorelSpace M] {b : A.Pure n} (g : Fundamental.Metric b)

/-- Formula (203) for *any* oriented cells, fixed before choosing the bundles. -/
theorem formula_203_coarse (f : Fin n → Factor A) (R : OrientedCells A (2*n) Y T) :
    topNumber g f =
      (R.fundamentalValue (ordinaryProduct fun i => ordinaryC1 h (f i).obj) : ℂ) := by
  have he := R.D.ordinary_period_dim h R.charted f (List.ofFn id) (by simp : 2*(List.ofFn
    (id : Fin n → Fin n)).length = 2*n) R.fundamental R.closed
  rw [List.map_ofFn,Function.comp_id,← R.fundamental_integral g,FaceMap.pull_inDegree] at he
  rw [OrientedCells.fundamentalValue_product]
  exact he

/-- Formula (202) on a complex surface, with the same fixed cells for all pairs. -/
theorem formula_202_coarse {a : A.Pure 2} (G : Fundamental.Metric a) (v w : Factor A)
    (R : OrientedCells A 4 Y T) :
    intersection G v.metric w.metric =
      (R.fundamentalValue (ordinaryCup (ordinaryC1 h v.obj) (ordinaryC1 h w.obj)) : ℂ) := by
  rw [← ChernProduct.formula_202,formula_203_coarse h G ![v,w] R,ordinaryProduct_pair]
  rfl

end
end ANNS.ChapterIII.IntersectionCup
