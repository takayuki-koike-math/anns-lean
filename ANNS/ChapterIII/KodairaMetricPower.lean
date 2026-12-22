module

public import ANNS.ChapterIII.KodairaPowerMap

/-! # ANNS v1.2 pp.483–484. Tensor powers multiply the logarithmic metric ratio -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


theorem same_ratio (h g k : L.data.Metric) (he : ∀ y, h.ψ g y = h.ψ k y) : g = k := by
  have e : g.form = k.form := by
    funext y
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    rw [h.rescale g,h.rescale k,he]
  cases g
  cases k
  cases e
  rfl

theorem ratio_self (h : L.data.Metric) (y : X) : h.ψ h y = 0 := by
  obtain ⟨a,ha⟩ := L.data.displays_cover y
  rw [h.psi_apply h a ha,sub_self]

variable [T2Space X] [ParacompactSpace X]

theorem ratio_product (g g' : K.data.Metric) (h h' : L.data.Metric) (y : X) :
    (productMetric K L g h).ψ (productMetric K L g' h') y = g.ψ g' y + h.ψ h' y := by
  obtain ⟨a,ha⟩ := K.data.displays_cover y
  obtain ⟨d,hd⟩ := L.data.displays_cover y
  have hy : y ∈ (combined K L a d).base := ⟨ha,hd⟩
  rw [Metric.psi_apply _ _ _ hy,g.psi_apply g' a ha,h.psi_apply h' d hd,
    productMetric,productMetric,product_weight K L a d g' h' _ ha hd,
    product_weight K L a d g h _ ha hd]
  ring

theorem ratio_power (h g : L.data.Metric) (j : ℕ) (y : X) :
    (powerMetric L h j).ψ (powerMetric L g j) y = (j : ℝ) * h.ψ g y := by
  induction j with
  | zero =>
    rw [powerMetric,powerMetric,ratio_self, Nat.cast_zero,zero_mul]
  | succ j ih =>
    refine (ratio_product (Line.power L j) L (powerMetric L h j)
      (powerMetric L g j) h g y).trans ?_
    rw [ih,Nat.cast_succ,add_mul,one_mul]

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
