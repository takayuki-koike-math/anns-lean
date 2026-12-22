module

public import ANNS.ChapterIII.HodgeStokes
public import ANNS.ChapterIII.DistributionSupportClass
public import ANNS.ChapterIII.MultiplyTests
public import ANNS.ChapterIII.PositiveTestRestriction
public import ANNS.ChapterIII.TestExtensionMap

/-! # ANNS III.2.146. Chart tests of global forms supported in one display -/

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
    {P : Presentation A V r} (a b : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

open Plurisubharmonic.Representation

/-- The linear retraction will only be used on the image of includeForm. -/
def retractTest (U : Opens (H n)) : Local U →ₗ[ℂ] Field (Test U) n :=
  ((includeForm U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (includeForm_injective U))).choose

theorem retract_eq (η : Field (Test U) n) : retractTest U (includeForm U η) = η :=
  LinearMap.congr_fun ((includeForm U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (includeForm_injective U))).choose_spec η

theorem retract_on {S : Set (H n)} (v : Local U) (hs : IsCompact S) (he : S ⊆ U)
    (hv : ∀ z ∈ U,z ∉ S → evaluate U z v = 0) :
    includeForm U (retractTest U v) = v := by
  obtain ⟨φ,_,hφ⟩ := bump hs he
  let η := Frame.multiply v (complexify U φ ⊗ₜ[ℂ] (1 : Alg n))
  have h : includeForm U η = v := by
    apply evaluate_ext
    intro z hz
    unfold η
    rw [Frame.include_ev,Frame.ev_multiply,Frame.ev_simple,complexify_eval]
    by_cases h : z ∈ S
    · rw [hφ z h,Complex.ofReal_one,one_smul,mul_one]
    rw [hv z hz h,zero_mul]
  exact (congrArg (includeForm U) ((congrArg (retractTest U) h.symm).trans (retract_eq η))).trans h

abbrev read (a : P.Display) (α : P.BaseForm ⊤) := α.val ⟨a,le_top⟩

theorem carried_test (ha : Carried α K) (hk : IsCompact K) (hs : K ⊆ a.base) :
    includeForm a.domain (retractTest a.domain (read a α)) = read a α := by
  refine retract_on _ (hk.image_of_continuousOn (a.e.continuousOn.mono
    (show K ⊆ a.e.source from hs.trans a.source))) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact a.to_domain (hs hx)
  exact fun z hz h => ha ⟨a,le_top⟩ z hz (fun h' => h ⟨_,h',a.e.right_inv hz.1⟩)

def localAction (T : Forms P k) (a : P.Display) : Local a.domain →ₗ[ℂ] ℂ :=
  (action a.domain (T.val a)).comp (retractTest a.domain)

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing