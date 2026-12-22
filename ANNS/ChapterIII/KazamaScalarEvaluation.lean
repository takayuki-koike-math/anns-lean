module

public import ANNS.ChapterIII.KazamaPotentialReduction
public import ANNS.ChapterIII.LocalZeroColumn

/-! # ANNS III.2.203. Evaluation of scalar forms of degree zero on arbitrary opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open scoped ContDiff TensorProduct
open Filter Set
variable {x : X} {f g : X → ℂ}

open Bidegree.WithFrame.Connection
variable {v w : Sections A U 0 0}

/-- The representative is an ordinary function. No condition is put on its values outside U. -/
def Represents (v : Sections A U 0 0) (f : X → ℂ) : Prop :=
  ∀ (a : (line A).Display) (ha : a.base ≤ U) (x : X), x ∈ a.base →
    evaluate a.domain (a.e x) (coeff a ha v) = unitForm a.dim (f x)

theorem Represents.cut (h : Represents v f) (i : T ≤ U) :
    Represents (Potentials.cut i v) f := fun a ha => h a (ha.trans i)

theorem Represents.sub (h : Represents v f) (k : Represents w g) :
    Represents (v - w) (fun y => f y - g y) := by
  intro a ha x hx
  rw [map_sub,map_sub,h a ha x hx,k a ha x hx,map_sub]

theorem Represents.congr (h : Represents v f) (e : EqOn f g U) : Represents v g := by
  intro a ha x hx
  rw [h a ha x hx,e (ha hx)]

theorem Represents.unique (h : Represents v f) (k : Represents w f) : v = w := by
  apply coeff_ext
  intro a ha
  apply evaluate_ext
  intro z hz
  have H := (h a ha _ (a.from_domain hz)).trans (k a ha _ (a.from_domain hz)).symm
  rwa [a.e.right_inv hz.1] at H

def readZero (v : Sections A U 0 0) (a : (line A).Display) (ha : a.base ≤ U) :
    Scalar a.domain := (zero_form.mp (typed a ha v)).choose

theorem read_column (v : Sections A U 0 0) (a : (line A).Display) (ha : a.base ≤ U) :
    Connection.scalar a.domain (readZero v a ha) = coeff a ha v :=
  (zero_form.mp (typed a ha v)).choose_spec

theorem read_agree (v : Sections A U 0 0) (a b : (line A).Display)
    (hb : b.base ≤ U) (i : a.base ≤ b.base) (hx : x ∈ a.base) :
    (readZero v a (i.trans hb)).val (a.e x) = (readZero v b hb).val (b.e x) := by
  have c : readZero v a (i.trans hb) = (a.substitution b i).scalarMap (readZero v b hb) := by
    apply Connection.scalar_inj
    rw [read_column,← pull_scalar,read_column]
    have t := congrFun (Form.change v (standard a) (standard b) (i.trans hb) hb i) 0
    rw [standard_form a b] at t
    exact t
  rw [c,(a.substitution b i).scalarMap_apply _ (a.to_domain hx)]
  exact congrArg (fun y => (readZero v b hb).val (b.e y)) (a.e.left_inv (a.source hx))

theorem exists_rep (v : Sections A U 0 0) : ∃ f, Represents v f := by
  have one (x : X) : ∃ c : ℂ, ∀ (a : (line A).Display) (ha : a.base ≤ U), x ∈ a.base →
      (readZero v a ha).val (a.e x) = c := by
    by_cases hu : x ∈ U
    · obtain ⟨b,hb⟩ := (line A).displays_cover x
      let d := b.cut U
      have hd : x ∈ d.base := ⟨hb,hu⟩
      refine ⟨(readZero v d (b.cut_in U)).val (d.e x),fun a ha hx => ?_⟩
      have hl : x ∈ (a.cut d.base).base := ⟨hx,hd⟩
      exact (read_agree v (a.cut d.base) a ha (a.cut_le d.base) hl).symm.trans
        (read_agree v (a.cut d.base) d (b.cut_in U) (a.cut_in d.base) hl)
    exact ⟨0,fun _ ha hx => (hu (ha hx)).elim⟩
  choose f hf using one
  refine ⟨f,fun a ha x hx => ?_⟩
  rw [← read_column,scalar_eval,hf x a ha hx,unitForm_apply]

theorem Represents.read (h : Represents v f) (a : (line A).Display) (ha : a.base ≤ U)
    {z : H a.dim} (hz : z ∈ a.domain) :
    (readZero v a ha).val z = f (a.e.symm z) := by
  have t := h a ha _ (a.from_domain hz)
  rw [a.e.right_inv hz.1,← read_column,scalar_eval] at t
  exact (Function.LeftInverse.injective (constant_unit a.dim)) t

end ANNS.ChapterIII.Kazama.Potentials
