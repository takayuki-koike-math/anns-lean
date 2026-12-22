module

public import ANNS.ChapterIII.CupChartedSubdivision

/-! # Smooth signed parameters and elementary simplex geometry -/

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

theorem Oriented.congr {σ τ : ModelSpace p → H n} {o : ℤ} (h : Oriented σ o)
    (he : EqOn σ τ (simplex p)) : Oriented τ o := by
  obtain ⟨rfl,hj⟩ := h
  refine ⟨rfl,fun x hx => ?_⟩
  have eq : coordinateMap σ =ᶠ[𝓝 x] coordinateMap τ := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact congrArg _ (he (interior_subset hy))
  change 0 < (o:ℝ) * jac τ x
  unfold jac
  rw [← eq.fderiv_eq]
  exact hj x hx

namespace TopParameters
open ChartedSubdivision

/-- One smooth extension, in the very chart used to assign the sign. -/
def Signed (A : Atlas M) (s : ModelSpace p → M) (o : ℤ) : Prop :=
  ∃ a : (line A).Display, Fits s a.base ∧ Near (a.e ∘ s) a.domain ∧ Oriented (a.e ∘ s) o

theorem Signed.continuous {s : ModelSpace p → M} {o : ℤ} (h : Signed A s o) :
    ContinuousOn s (simplex p) := by
  obtain ⟨a,ha,⟨U,_,e,r,t⟩,_⟩ := h
  have hc := a.e.continuousOn_symm.comp (r.continuousOn.mono e)
    (show MapsTo (a.e ∘ s) (simplex p) a.e.target from fun _ hx => (t (e hx)).1)
  exact hc.congr fun _ hx => (a.e.left_inv (a.source (ha hx))).symm

def ordinary {s : ModelSpace p → M} {o : ℤ} (h : Signed A s o) : (singular M) _⦋p⦌ :=
  ULift.up (TopCat.ofHom ⟨fun x => s (fromStandard p x.down).val,
    (continuousOn_iff_continuous_domRestrict.mp h.continuous).comp
      ((continuous_fromStandard p).comp continuous_uliftDown)⟩)

def simplexOf {s : ModelSpace p → M} {o : ℤ} (h : Signed A s o) : (Space A) _⦋p⦌ := by
  refine ⟨ordinary h,?_⟩
  obtain ⟨a,ha,hn,_⟩ := h
  exact ⟨a,a.e ∘ s,hn,fun x =>
    (a.e.left_inv (a.source (ha (fromStandard p x.down).property))).symm⟩

theorem on_simplex {s : ModelSpace p → M} {o : ℤ} (h : Signed A s o) :
    EqOn ((diagram A).param (simplexOf h)) s (simplex p) := by
  intro x hx
  refine (param_eq _ ⟨x,hx⟩).trans ?_
  change s (fromStandard p (toStandard p ⟨x,hx⟩)).val = _
  rw [fromStandard_toStandard]

end TopParameters

namespace GeometricIteration

theorem simplex_inside (p : ℕ) : (interior (simplex p)).Nonempty := by
  let x : ModelSpace p := fun _ => 1 / (p + 1 : ℝ)
  have hs : ∑ i,x i < 1 := by
    simp only [x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have hi : IsOpen (Set.ofPred fun y : ModelSpace p => ∀ i, 0 < y i) := by
    rw [show (Set.ofPred fun y : ModelSpace p => ∀ i, 0 < y i) =
        ⋂ i, (Set.ofPred fun y : ModelSpace p => 0 < y i) by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have ho : IsOpen (Set.ofPred fun y : ModelSpace p => (∀ i, 0 < y i) ∧ (∑ i,y i) < 1) :=
    hi.inter (isOpen_lt (show Continuous (fun y : ModelSpace p => ∑ i,y i) by fun_prop)
      (continuous_const (y := (1:ℝ))))
  exact ⟨x,mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (ho.mem_nhds (show (∀ i,0 < x i) ∧ ∑ i,x i < 1 from ⟨fun _ => by unfold x; positivity,hs⟩))
    fun y hy => ⟨fun i => (hy.1 i).le,hy.2.le⟩)⟩

theorem nonneg {x : ModelSpace p} (hx : x ∈ simplex p) (i : Fin (p+1)) :
    0 ≤ barycentric p x i := (toStandard p ⟨x,hx⟩).weights_nonneg i

theorem inside_pos {x : ModelSpace p} (hx : x ∈ interior (simplex p)) (i : Fin (p+1)) :
    0 < barycentric p x i := by
  let y := (SimplexCurrents.vertex p i).val
  have hy : 0 < barycentric p y i := by
    unfold y
    rw [← toStandard_weights,toStandard_vertex]
    simp
  let f := fun t : ℝ => x + t • (x-y)
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa only [ContinuousWithinAt,f,zero_smul,add_zero] using (hc.continuousWithinAt (x:=0) (s:=Ioi 0))
  obtain ⟨t,ht',he⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have hp : 0 < t := ht'
  have hh := nonneg he i
  have h : barycentric p (f t) i = barycentric p x i + t * (barycentric p x i - barycentric p y i) := by
    cases i using Fin.cases with
    | zero =>
      change 1-(∑ j,(x j + t*(x j-y j))) =
        1-(∑ j,x j) + t*((1-∑ j,x j)-(1-∑ j,y j))
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
      ring
    | succ j => rfl
  rw [h] at hh
  nlinarith [nonneg (interior_subset hx) i]

end GeometricIteration
end ANNS.ChapterIII.IntersectionCup
