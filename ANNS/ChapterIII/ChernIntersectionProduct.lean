module

public import ANNS.ChapterIII.ChernProductSlots

/-! # ANNS III.2.146, (202)–(204). Top curvature numbers, including noncompact ambient manifolds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.ChernProduct

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}


open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory AnalyticGeometry
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

variable [T2Space X] [SigmaCompactSpace X] {b : A.Pure n}

section Ambient
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] (G : Fundamental.Metric b)

/-- Equation (203), de Rham expression. -/
def topNumber (f : Fin n → Factor A) := (Trace.manifold G).number (List.ofFn f)

theorem formula_203 (f : Fin n → Factor A) (σ : Equiv.Perm (Fin n)) :
    topNumber G (f ∘ σ) = topNumber G f :=
  (Trace.manifold G).perm (σ.ofFn_comp_perm f)

theorem topNumber_congr {f f' : Fin n → Factor A} (e : ∀ i,cl (f i) = cl (f' i)) :
    topNumber G f = topNumber G f' := by
  apply (Trace.manifold G).same_classes [] (u:=List.ofFn f) (v:=List.ofFn f')
  simp only [List.map_ofFn]
  exact congrArg List.ofFn (funext e)

/-- Formula (202) in complex dimension two. -/
theorem formula_202 {a : A.Pure 2} (g : Fundamental.Metric a) (v w : Factor A) :
    topNumber g ![v,w] = intersection g v.metric w.metric := by
  change Hodge.integral g (product (List.ofFn ![v,w])) = _
  rw [show List.ofFn ![v,w] = [v,w] from by simp [List.ofFn_succ],product_pair]
  rfl

theorem topNumber_metric (G' : Fundamental.Metric b) (f : Fin n → Factor A) :
    topNumber G f = topNumber G' f :=
  Hodge.integral_independent G G' _ (fun _ _ _ h => (h trivial).elim) isCompact_univ

end Ambient

open DivisorMetric DivisorMetric.CompactSupport
variable [SecondCountableTopology X] (D : Weil.Divisor A.object) (hd : IsCompact (Weil.support D))

def divisorTrace (a : A.Pure n) (hd : IsCompact (Weil.support D)) : Trace A :=
  Trace.ofCurrent a (intrinsicD D) (adapted_exists D a hd).choose_spec.intrinsic_support

/-- Equation (204), with an arbitrary ordered family of the remaining bundles. -/
def divisorNumber (a : A.Pure n) (hd : IsCompact (Weil.support D)) (f : Fin (n-1) → Factor A) :=
  (divisorTrace D a hd).number (List.ofFn f)

theorem divisorNumber_perm (a : A.Pure n) (f : Fin (n-1) → Factor A)
    (σ : Equiv.Perm (Fin (n-1))) :
    divisorNumber D a hd (f ∘ σ) = divisorNumber D a hd f :=
  (divisorTrace D a hd).perm (σ.ofFn_comp_perm f)

theorem divisorNumber_congr (a : A.Pure n) {f f' : Fin (n-1) → Factor A}
    (e : ∀ i,cl (f i) = cl (f' i)) :
    divisorNumber D a hd f = divisorNumber D a hd f' := by
  apply (divisorTrace D a hd).same_classes [] (u:=List.ofFn f) (v:=List.ofFn f')
  simp only [List.map_ofFn]
  exact congrArg List.ofFn (funext e)

theorem formula_204 [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    {h : (divisorBundle D).data.Metric} (ha : CompactSupport.Adapted D h)
    (f : Fin (n-1) → Factor A) :
    divisorNumber D b hd f =
      Hodge.integral G (wedge (curvature h) (product (List.ofFn f))) :=
  integral_common G ha (product_closed _)

end ANNS.ChapterIII.ComplexGeometry.ChernProduct