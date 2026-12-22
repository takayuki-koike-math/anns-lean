module

public import ANNS.ChapterIII.SubsetGeometricProduct

/-! # ANNS III.2, after (204). Intersections on arbitrary compact pure-dimensional analytic subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

namespace OnSubset
open AnalyticGeometry.Intersection
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X)
    {Z : Set A.object.space} (ha : AnalyticSubset A.object Z) (hc : IsCompact Z)
    (s : Source A.object Z) (b : s.smooth.chart.atlas.Pure p)

variable (T₀ : StrongDual ℂ (Source.Test A.manifold (chartDim a) C K (p*2)))
    (ht : IsIntegral A.manifold (chartDim a) C K Z p T₀)
    (χ : Cutoff A.manifold (chartDim a) Z) (f : Fin p → Factor A)

/-- The last display on p. 491. No choice of a resolution or of metrics on
the smooth model enters this definition. -/
def evaluateOn : ℂ :=
  T₀ (Cut A.manifold (chartDim a) C K χ
    (ambientForm a C (productCycle (List.ofFn f) List.length_ofFn).val))

include ht in
theorem model :
    evaluateOn a C K T₀ χ f = number ha hc s b (List.ofFn f) := by
  rw [evaluateOn,ht.eq_current s b]
  exact cutoff a C K ha hc s b _ List.length_ofFn χ

include ht ha hc in
theorem choices {C' : Centers A.manifold (chartDim a)} {K' : CompactExhaustion X}
    {T' : StrongDual ℂ (Source.Test A.manifold (chartDim a) C' K' (p*2))}
    (ht' : IsIntegral A.manifold (chartDim a) C' K' Z p T')
    (χ' : Cutoff A.manifold (chartDim a) Z) :
    evaluateOn a C K T₀ χ f = evaluateOn a C' K' T' χ' f := by
  obtain ⟨s,b,_⟩ := ht.formula
  exact (model a C K ha hc s b T₀ ht χ f).trans (model a C' K' ha hc s b T' ht' χ' f).symm

theorem symmetric (σ : Equiv.Perm (Fin p)) :
    evaluateOn a C K T₀ χ (f ∘ σ) = evaluateOn a C K T₀ χ f := by
  have he : productCycle (List.ofFn (f ∘ σ)) List.length_ofFn =
      productCycle (List.ofFn f) List.length_ofFn :=
    Subtype.ext (Subtype.ext (congrArg BaseForm.val (product_perm (σ.ofFn_comp_perm f))))
  rw [evaluateOn,evaluateOn,he]

include ht ha hc in
theorem classes {g : Fin p → Factor A} (e : ∀ i,cl (f i) = cl (g i)) :
    evaluateOn a C K T₀ χ f = evaluateOn a C K T₀ χ g := by
  obtain ⟨s,b,_⟩ := ht.formula
  rw [model a C K ha hc s b _ ht,model a C K ha hc s b _ ht]
  apply compare (regular s) (functional ha hc s b) [] (u:=List.ofFn f) (v:=List.ofFn g)
  simp only [List.map_ofFn]
  exact congrArg List.ofFn (funext e)

include ht ha hc in
theorem first_chern {g : Fin p → Factor A}
    (e : ∀ i,Picard.c1 (example_2_31_i A.manifold) (Line.cl (f i).obj) =
      Picard.c1 (example_2_31_i A.manifold) (Line.cl (g i).obj)) :
    evaluateOn a C K T₀ χ f = evaluateOn a C K T₀ χ g := by
  let _ := A.locallyCompact
  exact classes a C K ha hc T₀ ht χ f (fun i => cl_congr _ _ _ (e i))

include ha hc in
theorem tensor_slot (l r : List (Factor A)) (u w : Factor A)
    (m : (Line.tensor u.obj w.obj).data.Metric) :
    number ha hc s b (l ++ ⟨Line.tensor u.obj w.obj,m⟩ :: r) =
      number ha hc s b (l ++ u :: r) + number ha hc s b (l ++ w :: r) := by
  let _ := A.locallyCompact
  exact add (regular s) (functional ha hc s b) l r (cl_tensor (example_2_31_i A.manifold) u w m)

end OnSubset


end ANNS.ChapterIII.ComplexGeometry.CurveMass