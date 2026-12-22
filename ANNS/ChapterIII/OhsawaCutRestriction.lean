module

public import ANNS.ChapterIII.OhsawaExtend

/-! # ANNS III.2.194. Restriction and commutation of cutoff with the comparison of frames. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2420000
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
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
variable {χ : X → ℝ} (d : A.RealCOn ∞ χ univ)
    (k : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0)

abbrev onOpen (U : Opens X) : L.data.Form ⊤ p q →ₗ[ℂ] L.data.Form U p q :=
  L.data.restrictForm p q (show U ≤ ⊤ from le_top)

theorem cut_zero (v : L.data.Form U p q) (e : ∀ x ∈ W, χ x = 0) :
    onOpen W (cut d k v) = 0 := by
  apply Form.point_ext
  intro a x hx hw i
  rw [onOpen,Form.point_restrict _ _ _ hx hw,cut_point d k v a hx,e x hw,
    Complex.ofReal_zero,zero_smul,Form.point_zero]

theorem cut_one (v : L.data.Form U p q) (l : W ≤ U) (e : ∀ x ∈ W, χ x = 1) :
    onOpen W (cut d k v) = L.data.restrictForm p q l v := by
  apply Form.point_ext
  intro a x hx hw i
  rw [onOpen,Form.point_restrict _ _ _ hx hw,Form.point_restrict _ _ _ hx hw,
    cut_point d k v a hx,e x hw,Complex.ofReal_one,one_smul]

theorem read_ext {v w : L.data.Form U p q}
    (h : ∀ (C : Chart X) (a : A.Admits C) (x : X), x ∈ C.e.source → x ∈ U →
      readForm F v C a x = readForm F w C a x) : v = w := by
  apply Form.point_ext
  intro a x hx hu i
  let t := (inFrame F a.chart a.admitted).val
  have ht : x ∈ t.base := ⟨a.source hx,hu⟩
  have e : Form.point v t x 0 = Form.point w t x 0 :=
    h a.chart a.admitted x (a.source hx) hu
  rw [Form.point_change v a t hx ht hu i,Form.point_change w a t hx ht hu i,
    Fin.sum_univ_one,Fin.sum_univ_one,e]

theorem read_cut (v : L.data.Form U p q) (C : Chart X) (a : A.Admits C)
    (hx : x ∈ C.e.source) (hu : x ∈ U) :
    readForm F (onOpen U (cut d k v)) C a x = (χ x : ℂ) • readForm F v C a x := by
  let t := (inFrame F C a).val
  have ht : x ∈ t.base := ⟨hx,hu⟩
  exact (Form.point_restrict _ t le_top ht hu _).trans (cut_point d k v t ht 0)

theorem cut_convert (v : L.data.Form U p q) :
    onOpen U (cut d k (convertForm F G v)) = convertForm F G (onOpen U (cut d k v)) := by
  apply read_ext G
  intro C a x hx hu
  rw [read_cut G d k _ C a hx hu,convert_point F G _ C a hx hu,
    convert_point F G _ C a hx hu,read_cut F d k _ C a hx hu]

theorem cut_dbar (v : L.data.Form U p q) :
    onOpen U (N.data.dbar ⊤ p q (cut d k (convertForm F G v))) =
    convertForm F G (onOpen U (L.data.dbar ⊤ p q (cut d k v))) := by
  change N.data.dbar U p q (onOpen U (cut d k (convertForm F G v))) =
    convertForm F G (L.data.dbar U p q (onOpen U (cut d k v)))
  rw [cut_convert,convert_dbar]

end ANNS.ChapterIII.Ohsawa
