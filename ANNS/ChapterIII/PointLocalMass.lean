module

public import ANNS.ChapterIII.PointScalarAction
public import ANNS.ChapterIII.PointGeometricOutside

/-! # ANNS III.2.142, (198)–(199). Point evaluation agrees with the intrinsic divisor current -/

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
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry AnalyticGeometry.Principal Integration.Source
variable [T2Space X] [SecondCountableTopology X]
    (b : A.Pure 1) (D : Weil.Divisor A.object) (q : X)
    (u : DivisorMetric.Adapted D)

def sliceOne : H 1 ≃L[ℂ] ℂ × H 0 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,Module.finrank_self]
    simp [H])

theorem at_local {x : X} (P : Weil.Component A.object) (hx : x ∈ P.val)
    (u : DivisorMetric.Adapted (single P))
    {f : X → ℂ} (hf : (divisorBundle (single P)).data.SmoothOn ⊤ f)
    {K : Set X} (hk : IsCompact K) (hs : K ⊆ (adaptedWindow (single P) b q u).base)
    (he : ∀ y ∉ K,f y = 0) :
    let a := adaptedWindow (single P) b q u
    2 * localAction (intrinsicD (single P)).val a (Pairing.read a
      (Hodge.scale (inFrames _ (ChernProduct.unitForm A)) hf)) = f x := by
  let a := adaptedWindow (single P) b q u
  let h := A.manifold
  let c := chartDim b
  let C := centers h c
  let L := exhaustion h c
  obtain ⟨T,ht,_⟩ := lemma_2_139_small (single P) b C L le_rfl
  obtain ⟨φ,hφ⟩ := scalar_test a hf hk hs he
  dsimp only
  rw [scalar_action a hf φ hφ sliceOne]
  by_cases hx' : x ∈ (c.coord q).source
  · rw [on_point_local h c C L P hx ht.1 hx' (ht.2 q u) sliceOne φ]
    change φ (a.e x) = f x
    by_cases hh : a.e x ∈ a.domain
    · rw [hφ _ hh,a.e.left_inv hx']
    have hv : a.e x ∉ tsupport φ := fun i => hh (φ.tsupport_subset i)
    rw [image_eq_zero_of_notMem_tsupport hv,he x (fun i => hh (a.to_domain (hs i)))]
  rw [on_point_outside h c C L P hx ht.1 hx' (ht.2 q u) sliceOne φ]
  exact (he x (fun i => hx' (a.source (hs i)))).symm


end ANNS.ChapterIII.ComplexGeometry.CurveMass