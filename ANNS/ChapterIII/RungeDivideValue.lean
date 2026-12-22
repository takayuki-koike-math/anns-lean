module

public import ANNS.ChapterIII.RungeOutsideEquation

/-! # ANNS III.2.179. A section divided by the canonical section as a meromorphic function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

open Descent.Frame (sec resM)

theorem local_read (e : Equation P) (t : sec (bundle A P).sheaf ⊤) (x : e.domain) :
    evalFrame _ ((bundle A P).data.localFrame e) x.val ((bundle A P).data.fromSheaf ⊤ t) =
      A.object.value x (coord e.defines (cutO P le_top (divide P ⊤ t))) := by
  change ((bundle A P).data.localFrame e).read x.val _ 0 = _
  rw [(bundle A P).data.read_localFrame (i:=e) x.property]
  have a := divide_value P e le_rfl (resM (T:=⊤) le_top t) x
  rw [divide_res] at a
  refine a.trans (congrArg (A.object.value x) ?_)
  apply incl_injective
  rw [coord_mul]

theorem coord_one (h : Defines P (1 : (M A.object U)ˣ)) (s : O P ⊤) :
    res le_top s.val = incl A.object U (coord h (cutO P le_top s)) := by
  rw [coord_mul,Units.val_one,mul_one]
  rfl

theorem frame_one (h : Defines P (1 : (M A.object U)ˣ)) (x : U) :
    evalFrame _ ((bundle A P).data.localFrame (⟨U,1,h⟩ : Equation P)) x.val (sectionD P hP) = 1 := by
  have he : Twist.coefficient hP h = 1 := by
    apply incl_injective
    rw [map_one]
    exact canonical_coordinate hP h
  have hu : evalFrame _ ((bundle A P).data.localFrame (⟨U,1,h⟩ : Equation P)) x.val
      (sectionD P hP) = A.object.value x (Twist.coefficient hP h) := frame_value P hP ⟨U,1,h⟩ x
  rw [hu,he,map_one]

theorem read_eq {M : HolBundle.Object A 1} {s : Global M}
    (hs : ∀ x,x ∈ U ↔ ev M x s ≠ 0) (E : M.data.Frame U) (v : Global M)
    (x : U) (h : evalFrame M E x.val s = 1) :
    evalFrame M E x.val v = readSection s hs v x := by
  let hn := fun (y : X) (hy : y ∈ U) => (hs y).mp hy
  obtain ⟨c,hc⟩ := section_span s (hn _ x.property) (ev M x.val v)
  have hv (F : M.data.Frame U) (ht : evalFrame M F x.val s = 1) :
      evalFrame M F x.val v = c := by
    change F.read x.val (ev M x.val v) 0 = _
    rw [hc,map_smul,Pi.smul_apply,smul_eq_mul]
    exact (congrArg (fun w => c*w) ht).trans (mul_one _)
  exact (hv E h).trans (hv (sectionFrame s hn) (section_read s hn x.property)).symm

end ANNS.ChapterIII.CurveRunge
