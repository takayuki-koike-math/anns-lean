module

public import ANNS.ChapterIII.EllipticVariationTangent

/-! # ANNS Exercise III.1. Every chart has a holomorphic lift of each constant base field -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

open AnalyticGeometry.Adjunction HolBundle HolBundle.Presentation
open scoped Manifold

def direction (c : ℂ) (t : base) : TB.V t := TB.data.write center t (fun _ => c)

theorem direction_good (c : ℂ) (t : base) : TB.data.Good (direction c) t :=
  TB.data.good_write (i:=center) (f:=fun _ _ => c) (base_source t) analyticAt_const

theorem horizontal {c : ℂ} (h : x ∈ (coords y.2).source) (v : TX.V x) :
    push x v = direction c (project x) ↔ TX.data.read y x v 0 = c := by
  have hl : project x ∈ TB.data.U center := base_source _
  have e : TB.data.read center (project x) (direction c (project x)) = fun _ => c :=
    TB.data.read_write hl _
  constructor
  · intro he
    have hk := push_read h center v
    rw [he,e] at hk
    exact congrFun hk.symm 0
  intro hv
  apply (TB.data.frameEquiv center (project x) hl).injective
  change TB.data.read center (project x) (push x v) = _
  rw [push_read h]
  change _ = TB.data.read center (project x) (direction c (project x))
  rw [e]
  funext i
  rw [Subsingleton.elim i 0]
  exact hv

def localField (y : Total) (c : ℂ) (x : Total) : TX.V x :=
  TX.data.write y x ![c,0]

theorem local_lift (x : Total) (c : ℂ) :
    ∃ U : Opens Total,x ∈ U ∧ ∃ s : ∀ z,TX.V z,
      ∀ y ∈ U,TX.data.Good s y ∧ push y (s y) = direction c (project y) := by
  refine ⟨TX.data.U x,coord_mem x,localField x c,fun y hy => ?_⟩
  refine ⟨TX.data.good_write (i:=x) (f:=fun _ => ![c,0]) hy analyticAt_const,
    (horizontal (y:=x) hy _).mpr ?_⟩
  rw [localField,TX.data.read_write hy]
  rfl

end ANNS.ChapterIII.EllipticVariation
