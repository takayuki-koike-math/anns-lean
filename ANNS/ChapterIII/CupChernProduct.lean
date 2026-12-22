module

public import ANNS.ChapterIII.CupChernRepresentatives

/-! # ANNS III.2, (202)–(203). The integral Chern cup product and all curvature periods -/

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

open ChernData

namespace Diagram
variable (D : Diagram A Y)

def forms (f : K → Factor A) (ks : List K) : Cochain Y ℂ (2*ks.length) :=
  D.periods (2*ks.length) (ChernProduct.product (ks.map f))

variable [Finite K] {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}

theorem Small.factor {D : Diagram A Y} (d : D.Small (commonOpen E) l) (k : K) :
    D.Small (E k).cover.W ((fun i => i k) ∘ l) := by
  intro p s i x hx
  exact common_le E (labels l s i) k (d s i hx)

theorem Small.charted {D : Diagram A Y} (d : D.Small (commonOpen E) l) (k : K) :
    D.Charted := by
  intro p s
  let j := (head l s) k
  exact ⟨sameChart ((E k).cover.chart j),fun _ hx =>
    (E k).cover.subordinate j (Small.first (d.factor k) s hx)⟩

variable (c : D.Charted) (d : D.Small (commonOpen E) l)

def chern (k : K) : Z Y ℤ 2 :=
  Small.readZ (d.factor k) c (E k).z (E k).closed

def classOne (k : K) : Cohomology Y ℤ 2 := proj Y ℤ 2 (D.chern c d k)

theorem descend (k : K) (ks : List K) :
    Descent l (D.chern c d k) (D.forms f (k::ks)) (D.forms f ks) :=
  D.chern_step (E k).cover (f k).metric c l (fun i => i k) (d.factor k) (E k).z
    (E k).closed (E k).boundary (product_closed (ks.map f)) (2*ks.length)

theorem integral_lift (ks : List K) :
    Lifts (zProduct (D.chern c d) ks) (D.forms f ks) :=
  lift_periods l _ _ (D.periods_one c) (D.descend c d) ks

theorem integral_class (ks : List K) :
    ∃ w : Z Y ℂ (2*ks.length),w.val = D.forms f ks ∧
      proj Y ℂ _ w = coefficientCohomology Y (additive (Int.castRingHom ℂ)) _
        (cupProduct (D.classOne c d) ks) := by
  change ∃ w : Z Y ℂ (2*ks.length), w.val = D.forms f ks ∧
    proj Y ℂ _ w = coefficientCohomology Y (additive (Int.castRingHom ℂ)) _
      (cupProduct (proj Y ℤ 2 ∘ D.chern c d) ks)
  rw [← proj_product]
  exact D.integral_lift c d ks

theorem period_cup (ks : List K) (z : Chain Y (2*ks.length)) (hz : NoBoundary z) :
    valueAt ℂ z (D.forms f ks) =
      (evaluate ℤ z hz (cupProduct (D.classOne c d) ks) : ℂ) :=
  period_formula l (D.chern c d) _ (D.periods_one c) (D.descend c d) ks z hz

end Diagram

end ANNS.ChapterIII.IntersectionCup
