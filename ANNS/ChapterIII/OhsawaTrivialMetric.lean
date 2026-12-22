module

public import ANNS.ChapterIII.OhsawaSemipositive
public import ANNS.ChapterIII.BundleBaseChange
public import ANNS.ChapterIII.LineNormDescent
public import ANNS.ChapterIII.TrivialPresentation
public import ANNS.ChapterIII.PshAtlasJoint

/-! # ANNS III.2.195. The metric of weight ψ on the product line and its curvature in pure charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2490000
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
open Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ}
local notation "L" => ProductBundle.bundle A 1

abbrev standard (b : A.Pure n) (x : X) : (L).Display :=
  (Metric.center L b x).val

theorem identity_change (b : A.Pure n) (x y z : X)
    (hx : z ∈ (standard b x).base) (hy : z ∈ (standard b y).base) :
    (standard b x).coefficient (standard b y) 0 0 z = 1 := by
  let i := ((L).cover x).choose
  let j := ((L).cover y).choose
  have h : z ∈ (L).U i := hx.2
  have k : z ∈ (L).U j := hy.2
  change ((L).localFrame i).read z (((L).localFrame j).write z (Pi.single 0 1)) 0 = 1
  rw [(L).read_localFrame h,(L).write_localFrame k,ProductBundle.read,ProductBundle.write]
  simp

def normData (b : A.Pure n) (d : A.RealCOn ∞ ψ univ) : Metric.NormData L X where
  chart := standard b
  value _ y := Real.exp (-ψ y)
  cover x := ⟨x,Metric.center_mem L b x⟩
  pos _ y _ := Real.exp_pos _
  smooth x := by
    let a := standard b x
    have h : (a.domain : Set (H a.dim)) ⊆ Atlas.coordsOn a.chart (univ : Set X) :=
      fun z hz => ⟨hz.1,trivial⟩
    exact ((d.chart a.admitted).mono h).neg.exp
  change x y z hx hy := by simp [identity_change b x y z hx hy]

def weightedMetric (b : A.Pure n) (d : A.RealCOn ∞ ψ univ) : (L).Metric :=
  (normData b d).metric

theorem weighted_length (b : A.Pure n) (d : A.RealCOn ∞ ψ univ) (x : X)
    (hy : y ∈ (standard b x).base) :
    (weightedMetric b d).lengthSq (standard b x) y = Real.exp (-ψ y) :=
  (normData b d).length x hy

theorem weighted_local (b : A.Pure n) (d : A.RealCOn ∞ ψ univ) (x : X)
    {z : H n} (hz : z ∈ (standard b x).domain) :
    (weightedMetric b d).weight (standard b x) ((b.coord x).symm z) = ψ ((b.coord x).symm z) := by
  rw [Metric.weight,weighted_length (y:=(b.coord x).symm z) b d x ((standard b x).from_domain hz),Real.log_exp,neg_neg]

def levi (b : A.Pure n) (ψ : X → ℝ) (x : X) : OneOne.Mat n :=
  matrix (ψ ∘ (b.coord x).symm) (b.coord x x)

theorem weighted_curvature (b : A.Pure n) (d : A.RealCOn ∞ ψ univ) (x : X) :
    centralCurvature (weightedMetric b d) b x = levi b ψ x := by
  let a := standard b x
  let z : a.domain := atCenter L b x
  apply ppForm_single_injective n
  change ppForm singleRow (curvatureMatrix (weightedMetric b d) a z) = _
  rw [curvature_pp]
  apply (weightedMetric b d).curvature_of_weight a z.property (ψ ∘ (b.coord x).symm)
  filter_upwards [a.domain.isOpen.eventually_mem z.property] with w hw
  exact weighted_local b d x hw

theorem levi_nonneg (b : A.Pure n) (d : A.RealCOn ∞ ψ univ)
    (s : A.PshOn (Plane.ofReal ψ) univ) (x : X) : (levi b ψ x).PosSemidef :=
  (proposition_2_81 (Atlas.open_coords (⟨n,b.coord x⟩ : Chart X) isOpen_univ)
    ((d.chart (b.admitted x)).of_le (by simp))).mp
    (Atlas.psh_coords (b.admitted x) s) _ (Atlas.mem_coords (b.mem x) (mem_univ x))

end ANNS.ChapterIII.Ohsawa


