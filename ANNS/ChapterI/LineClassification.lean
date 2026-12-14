module

public import ANNS.ChapterI.LineCompare
public import ANNS.ChapterI.LineMetrizable

/-! # ANNS I.7.37 · complex line bundles and ordinary integral cohomology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CousinData TopologicalSpace
universe u
variable {X ι : Type u} [TopologicalSpace X]
variable {P : Good X ι} {a b : Data P} {n n' : Cycles P}

section Fixed

variable [MetrizableSpace X]

theorem represent (P : Good X ι) (Q : DataClasses X ℂˣ) :
    ∃ n : Cycles P,∃ a : Data P,a.ordinary = Q ∧ Rep a n := by
  obtain ⟨a,rfl⟩ := onCover_surjective P Q
  obtain ⟨n,h⟩ := exists_rep a
  exact ⟨n,a,rfl,h⟩

def chern (P : Good X ι) (Q : DataClasses X ℂˣ) : H2 P :=
  toH (represent P Q).choose

theorem chern_of_rep (h : Rep a n) : chern P a.ordinary = toH n := by
  obtain ⟨b,hb,r⟩ := (represent P a.ordinary).choose_spec
  exact (compare r h).mp hb

theorem chern_bijective (P : Good X ι) : Bijective (chern P) := by
  constructor
  · intro Q Q' h
    obtain ⟨a,ha,ra⟩ := (represent P Q).choose_spec
    obtain ⟨b,hb,rb⟩ := (represent P Q').choose_spec
    exact ha.symm.trans (((compare ra rb).mpr h).trans hb)
  · intro c
    obtain ⟨n,rfl⟩ := toH_surjective P c
    obtain ⟨a,h⟩ := realize n
    exact ⟨a.ordinary,chern_of_rep h⟩

def classify (P : Good X ι) : DataClasses X ℂˣ ≃ H2 P :=
  Equiv.ofBijective (chern P) (chern_bijective P)

end Fixed

abbrev Lines (X : Type u) [TopologicalSpace X] := BundleClasses X ℂˣ ℂ
abbrev IntegralH2 (X : Type u) [TopologicalSpace X] :=
  AlgebraicTopology.SingularCohomology X ℤ 2

open SimplicialStars

/-- Classification for an arbitrary locally finite triangulation, including infinite ones. -/
def remark_I_7_37 (T : Triangulation X ι) : Lines X ≃ IntegralH2 X :=
  let := metric_of_triangulation T
  ((mini_exercise_7_26 X ℂˣ ℂ).trans (classify (stars T))).trans
    (T.ordinaryAbelianCechEquiv ℤ 2).symm.toEquiv

theorem remark_I_7_37_apply (T : Triangulation X ι) (A : Lines X)
    {c : Data (stars T)} {z : Cycles (stars T)}
    (hc : (mini_exercise_7_26 X ℂˣ ℂ) A = c.ordinary) (hz : Rep c z) :
    (T.ordinaryAbelianCechEquiv ℤ 2) (remark_I_7_37 T A) = toH z := by
  let := metric_of_triangulation T
  change (T.ordinaryAbelianCechEquiv ℤ 2)
    ((T.ordinaryAbelianCechEquiv ℤ 2).symm (chern (stars T) ((mini_exercise_7_26 X ℂˣ ℂ) A))) = _
  rw [LinearEquiv.apply_symm_apply,hc,chern_of_rep hz]

theorem classification (h : Triangulable X) : Nonempty (Lines X ≃ IntegralH2 X) := by
  obtain ⟨ι,⟨T⟩⟩ := h
  exact ⟨remark_I_7_37 T⟩

end ANNS.LineClass
