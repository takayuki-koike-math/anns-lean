module

public import ANNS.ChapterIII.CupManifoldIntegral
public import ANNS.ChapterIII.ChernIntersectionProduct

/-! # ANNS III.2, (202)–(203). Cup products and curvature numbers in top degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

open ChernData

def cupInDegree {K : Type} (c : K → Cohomology Y ℤ 2)
    (ks : List K) (e : 2*ks.length = p) : Cohomology Y ℤ p :=
  e ▸ cupProduct c ks

def topCup (c : Fin n → Cohomology Y ℤ 2) : Cohomology Y ℤ (2*n) :=
  cupInDegree c (List.ofFn id) (by simp)

theorem topCup_pair (c : Fin 2 → Cohomology Y ℤ 2) :
    topCup c = cup (p:=2) (q:=2) rfl (c 0) (c 1) := by
  have h : List.ofFn (id : Fin 2 → Fin 2) = [0,1] := by simp [List.ofFn_succ]
  unfold topCup
  simp only [h]
  change cup (p:=2) (q:=2) rfl (c 0)
    (cup (p:=2) (q:=0) rfl (c 1) (proj Y ℤ 0 (unity Y ℤ))) = _
  rw [cup_one]

theorem integral_cup_dim [Finite K] (ks : List K) (e : 2*ks.length = p)
    (R : OrientedCells A p Y T) {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    (h : R.D.Small (commonOpen E) l) :
    Hodge.integral g (ChernProduct.product (ks.map f)) =
      (R.degree (cupInDegree (R.D.classOne R.charted h) ks e) : ℂ) := by
  subst p
  exact integral_cup g ks R h

/-- Compute (203) on *any* sufficiently fine oriented decomposition. -/
theorem formula_203 (f : Fin n → Factor A) (R : OrientedCells A (2*n) Y T)
    {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    (h : R.D.Small (commonOpen E) l) :
    topNumber g f = (R.degree (topCup (R.D.classOne R.charted h)) : ℂ) := by
  have he := integral_cup_dim g (List.ofFn id) (by simp) R h
  rw [List.map_ofFn,Function.comp_id] at he
  exact he

theorem formula_202 {a : A.Pure 2} (G : Fundamental.Metric a) (v w : Factor A)
    (R : OrientedCells A 4 Y T) {E : ∀ k,ChernData (![v,w] k)}
    {l : Y _⦋0⦌ → Indices E} (h : R.D.Small (commonOpen E) l) :
    intersection G v.metric w.metric =
      (R.degree (cup (p:=2) (q:=2) rfl (R.D.classOne R.charted h 0)
        (R.D.classOne R.charted h 1)) : ℂ) := by
  rw [← ChernProduct.formula_202,formula_203 G ![v,w] R h,topCup_pair]


end ANNS.ChapterIII.IntersectionCup
