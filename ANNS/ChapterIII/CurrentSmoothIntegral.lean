module

public import ANNS.ChapterIII.CompactCurrentIntegral
public import ANNS.ChapterIII.CurrentSmoothDensity
public import ANNS.ChapterIII.SerreIntrinsicIntegral

/-! # ANNS III.2.146. The current of a real form acts by wedge integration -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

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
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

theorem wedge_left (ha : Carried α K) (β : P.BaseForm ⊤) : Carried (wedge α β) K := by
  intro a z hz hy
  rw [wedge,wedge_eval,ha a z hz hy,zero_mul]

theorem piece_wedge (w : Weights P) (i : w.I) (α β : P.BaseForm ⊤) :
    read a (w.piece (wedge α β) i) = read a (wedge α (w.piece β i)) := by
  apply evaluate_ext
  intro z hz
  rw [w.piece_at a _ i hz]
  change _ • evaluate _ _ (read a α * read a β) =
    evaluate _ _ (read a α * read a (w.piece β i))
  rw [wedge_eval,wedge_eval,w.piece_at a _ i hz,mul_smul_comm]

theorem carried_of_vanish (hk : IsClosed K)
    (hs : ∀ a : P.Display,Disjoint (a.base : Set X) K → read a α = 0) : Carried α K := by
  intro a z hz ht
  let U : Opens X := ⟨Kᶜ,hk.isOpen_compl⟩
  have h : z ∈ (a.val.cut U).domain := ⟨hz.1,hz.2,ht⟩
  refine (cut_point a.val U α h).symm.trans ?_
  rw [hs (a.val.cut U) (disjoint_left.mpr fun _ hx => hx.2),map_zero]

variable {b : A.Pure n} (g : Fundamental.Metric b)
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

omit [T2Space X] in
theorem piece_integral (w : Weights P) (i : w.I) (v : P.RealForms ⊤ k) (α : P.BaseForm ⊤) :
    Hodge.integral g (w.piece (wedge (P.asBase v) α) i) =
      2 ^ n * localAction (includeSmooth P k v) (w.chart i) (read (w.chart i) (w.piece α i)) := by
  let a := w.chart i
  have hs := w.carried (wedge (P.asBase v) α) i
  have he (y : X) (hy : y ∉ a.base) := Carried.value_zero g hs y (fun h => hy (w.sub i h))
  rw [integral_chart g _ ⟨a,le_top⟩ he,chart_integral _ v (w.carried α i) (w.compact i) (w.sub i)]
  change 2 ^ a.dim * (∫ z in (a.domain : Set (H a.dim)),
    density _ (evaluate a.domain z (read a (w.piece (wedge (P.asBase v) α) i)))) = _
  rw [piece_wedge]
  by_cases h : (a.domain : Set (H a.dim)).Nonempty
  · obtain ⟨z,hz⟩ := h
    rw [show (2:ℂ)^a.dim = 2^n from congrArg ((2:ℂ)^·) (dim_target a.admitted hz.1 b)]
  have hh := Set.not_nonempty_iff_eq_empty.mp h
  have hh' : ((w.chart i).domain : Set (H (w.chart i).dim)) = ∅ := hh
  simp only [hh,hh',setIntegral_empty,mul_zero]

theorem pair_integral (v : P.RealForms ⊤ k) (hv : v ∈ Compact.smooth P k) (α : P.BaseForm ⊤) :
    pair b (includeSmooth P k v) (Compact.include_compact P hv) α =
      Hodge.integral g (wedge (P.asBase v) α) := by
  obtain ⟨K,hk,hv'⟩ := hv
  have hc : Carried (P.asBase v) K := carried_of_vanish hk.isClosed hv'
  have hT : Carries (includeSmooth P k v) K :=
    fun a h => (congrArg (asCurrent a.domain) (hv' a h)).trans (map_zero _)
  obtain ⟨w,hw,_⟩ := Weights.exists_inside P b hk isOpen_univ (subset_univ _)
  rw [pair_eq b _ _ hT hk w hw,Weights.applyTo,Finset.mul_sum]
  simp_rw [← piece_integral g w _ v α]
  let u := wedge (P.asBase v) α
  have he (y : X) (hy : y ∈ K) : ∑ i,w.f i y = 1 := w.sum (hw hy)
  unfold Hodge.integral
  simp_rw [sum_density g (wedge (P.asBase v) α) (wedge_left hc α) w.smooth he]
  exact (integral_finsetSum _ fun i _ => Carried.integrable g (w.carried u i)
    (w.compact i)).symm

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing