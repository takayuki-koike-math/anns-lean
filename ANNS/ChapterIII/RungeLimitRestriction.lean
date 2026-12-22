module

public import ANNS.ChapterIII.RungeDivideValue
public import ANNS.ChapterIII.RungeDirectLimit

/-! # ANNS III.2.179. The actual restriction of the direct limit to an open without poles -/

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

variable (ho : ∀ x ∈ U,Cartier.value A.object x P = 1)

include ho in
def restrictStage (m : ℕ) : PoleSpace P m →+ A.Ring U :=
  (coord (off_pow P ho m)).toAddEquiv.toAddMonoidHom.comp (cutO _ le_top)

theorem stage_eq (m : ℕ) (s : PoleSpace P m) :
    incl A.object U (restrictStage P ho m s) = res le_top s.val :=
  (coord_one _ (off_pow P ho m) s).symm

def restrictLimit : PoleLimit hP →+ A.Ring U :=
  AddCommGroup.DirectLimit.lift (PoleSpace P) (increase hP) (A.Ring U) (restrictStage P ho) (by
    intro i j h s
    apply incl_injective A.object U
    rw [stage_eq,stage_eq]
    rfl)

theorem restrict_include (m : ℕ) (s : PoleSpace P m) :
    restrictLimit P hP ho (includePole hP m s) = restrictStage P ho m s := by
  rw [restrictLimit,includePole,AddCommGroup.DirectLimit.lift_of]

theorem restrict_meromorphic (s : PoleLimit hP) :
    incl A.object U (restrictLimit P hP ho s) = res le_top (meromorphic hP s) := by
  obtain ⟨m,t,rfl⟩ := exists_stage hP s
  rw [restrict_include,meromorphic_include,stage_eq]

theorem restrict_image (u : U → ℂ) :
    (∃ s,(restrictLimit P hP ho s).val = u) ↔ u ∈ algebra hP U := by
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨m,t,rfl⟩ := exists_stage hP s
    rw [restrict_include]
    exact ⟨m,t,restrictStage P ho m t,(stage_eq P ho m t).symm,
      fun x => Atlas.value (restrictStage P ho m t) x⟩
  rintro ⟨m,t,a,ha,h⟩
  refine ⟨includePole hP m t,?_⟩
  have hm : restrictStage P ho m t = a :=
    incl_injective A.object U ((stage_eq P ho m t).trans ha)
  rw [restrict_include,hm]
  exact funext fun x => (Atlas.value (A:=A) a x).symm.trans (h x)

end ANNS.ChapterIII.CurveRunge
