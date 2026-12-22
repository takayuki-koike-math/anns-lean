module

public import ANNS.ChapterIII.DivisorGeometricChart

/-! # ANNS III.2.139, (195), (201). Zero extension and local evaluation -/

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

open AnalyticGeometry AnalyticGeometry.Integration.DivisorCurrent Source
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext
variable [T2Space X] [SecondCountableTopology X]
    (D : Weil.Divisor A.object) (b : A.Pure n)

open Siu.Localized
variable (x : X) (u : DivisorMetric.Adapted D)
    (v : (line A).RealForms ⊤ k)

variable {f : X → ℂ} (hf : (divisorBundle D).data.SmoothOn ⊤ f)
    {J : Set X} (hj : IsCompact J) (hi : J ⊆ (adaptedWindow D b x u).base)
    (hs : ∀ y ∉ J,f y = 0)


variable (C : Centers A.manifold (chartDim b)) (K : CompactExhaustion X)

theorem window_sub : (adaptedWindow D b x u).domain ≤ domain A.manifold (chartDim b) x :=
  fun _ h => h.1

def localPiece : Source.Test A.manifold (chartDim b) C K k :=
  Siu.Localized.extend A.manifold (chartDim b) C K x (window_sub D b x u) k
    (adaptedTest D b x u v hf)

include hj hi hs in
theorem localPiece_at (y : X) :
    pointLM A.manifold (chartDim b) C K k y (localPiece D b x u v hf C K) =
      f y • atPoint A.manifold (chartDim b) C (ambientForm b C v) y := by
  let a := chartDim b
  by_cases hy : y ∈ (a.coord x).source
  · have hz := (a.coord x).map_source hy
    have he : localForm A.manifold a C (localPiece D b x u v hf C K).val x (a.coord x y) =
        f y • localForm A.manifold a C (ambientForm b C v) x (a.coord x y) := by
      rw [ambient_read b C v x hz]
      exact (extend_on A.manifold a C K x (window_sub D b x u) k _ hz).trans
        (weighted_chart D b x u v hf hj hi hs hy)
    apply ContinuousAlternatingMap.ext
    intro w
    change atPoint A.manifold a C (localPiece D b x u v hf C K).val y w = _
    rw [change_point A.manifold a C _ hy,he,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply,change_point A.manifold a C _ hy]
  have ho : y ∉ J := fun h => hy ((adaptedWindow D b x u).source (hi h))
  refine (extend_off A.manifold a C K x (window_sub D b x u) k _ hy).trans ?_
  rw [hs _ ho]
  apply ContinuousAlternatingMap.ext
  intro w
  exact (zero_mul _).symm

theorem localPiece_value (hn : 0 < n)
    {T₀ : StrongDual ℂ (Source.Test A.manifold (chartDim b) C K ((n-1)*2))}
    (ht : IsDivisorIntegral A.manifold (chartDim b) C K D T₀)
    (α : (line A).RealForms ⊤ ((n-1)*2)) :
    let d := adaptedWindow D b x u
    2^n * localAction (intrinsicD D).val d
      (Pairing.read d (Hodge.scale (placed (divisorBundle D).data α) hf)) =
      T₀ (localPiece D b x u α hf C K) := by
  have he := (reads_intrinsic D b x C K ht u).full hn ht
  have ha := LinearMap.congr_fun he (adaptedTest D b x u α hf)
  refine (congrArg ((2:ℂ)^n * ·) ha).trans ?_
  exact mul_inv_cancel_left₀ (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0)) _


end ANNS.ChapterIII.ComplexGeometry.CurveMass