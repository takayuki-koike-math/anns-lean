module

public import ANNS.ChapterIII.CotangentEvaluation

/-! # ANNS v1.2 p.517, III.2.178. Existence and uniqueness of the metric dual in the actual tangent bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

open ComplexTangent TopologicalSpace Atlas HolBundle HolBundle.Presentation KodairaEmbedding
open CurveLocalOrder
open scoped ContDiff ComplexConjugate ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    (η : Global (Tangent.cotangent b)) (g : (Tangent.bundle b).data.Metric)
    {i x : X}



def gramAt (j y : X) : ℂ := g.form y (basisAt b j y) (basisAt b j y)

theorem gram_ne (hi : x ∈ (b.coord i).source) :
    gramAt b g i x ≠ 0 := ne_of_gt (g.pos x _ (basis_ne b hi))

def dualIn (j y : X) : (Tangent.bundle b).V y :=
  conj (localForm b η j y / gramAt b g j y) • basisAt b j y

theorem dualIn_spec (hi : x ∈ (b.coord i).source) (v : (Tangent.bundle b).V x) :
    covector b η x v = g.form x v (dualIn b η g i x) := by
  rw [evaluate b η hi]
  have he : g.form x v = component b i x v • g.form x (basisAt b i x) :=
    (congrArg (g.form x) (expansion b hi v).symm).trans (map_smul _ _ _)
  rw [he,dualIn,LinearMap.smul_apply,map_smulₛₗ,smul_eq_mul,smul_eq_mul,
    starRingEnd_apply,starRingEnd_apply,star_star]
  rw [show g.form x (basisAt b i x) (basisAt b i x) = gramAt b g i x from rfl,
    div_mul_cancel₀ _ (gram_ne b g hi),mul_comm]

theorem nondegenerate {u v : (Tangent.bundle b).V x}
    (he : ∀ w, g.form x w u = g.form x w v) : u = v := by
  by_contra hn
  have hp := g.pos x _ (sub_ne_zero.mpr hn)
  have hz : g.form x (u-v) (u-v) = 0 := by rw [map_sub,he (u-v),sub_self]
  exact (ne_of_gt hp) hz

def W (y : X) : (Tangent.bundle b).V y := dualIn b η g y y

theorem W_spec (x : X) (v : (Tangent.bundle b).V x) :
    covector b η x v = g.form x v (W b η g x) :=
  dualIn_spec b η g (b.mem x) v

theorem W_unique (x : X) (w : (Tangent.bundle b).V x)
    (hw : ∀ v, covector b η x v = g.form x v w) : w = W b η g x :=
  nondegenerate b g (fun v ↦ (hw v).symm.trans (W_spec b η g x v))

theorem W_local (hi : x ∈ (b.coord i).source) :
    W b η g x = dualIn b η g i x :=
  (W_unique b η g x _ (dualIn_spec b η g hi)).symm

theorem W_component (hi : x ∈ (b.coord i).source) :
    component b i x (W b η g x) = conj (localForm b η i x / gramAt b g i x) := by
  rw [W_local b η g hi,dualIn,component,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [show (Tangent.bundle b).data.read i x (basisAt b i x) 0 = 1 from basis_component b hi,mul_one]

theorem W_zero (x : X) :
    W b η g x = 0 ↔ ev (Tangent.cotangent b) x η = 0 := by
  change _ ↔ covector b η x = 0
  constructor
  · intro he
    apply LinearMap.ext
    intro v
    exact (W_spec b η g x v).trans (by rw [he,map_zero]; exact rfl)
  intro he
  apply nondegenerate b g
  intro v
  simp [← W_spec b η g,he]

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
