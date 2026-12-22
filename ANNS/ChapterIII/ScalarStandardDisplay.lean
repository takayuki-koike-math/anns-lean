module

public import ANNS.ChapterIII.DolbeaultTrivialH
public import ANNS.ChapterIII.ConjugateTransport
public import ANNS.ChapterIII.WedgeAdjoint

/-! # ANNS III.2.118. Computing in the canonical frame of the trivial line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

variable (a b : (line A).Display)

/-- Change only the frame, preserving both the chart and the chosen open subset. -/
def standard : (line A).Display where
  chart := a.chart
  admitted := a.admitted
  T := ⊤
  frame := (line A).localFrame ()
  base := a.base
  source := a.source
  valid := le_top

theorem entries_one (h : a.base ≤ b.base) {z : H a.dim} (hz : z ∈ a.domain) :
    ((standard a).entries (standard b) h 0 0).val z = 1 := by
  rw [((standard a).entries_eq (standard b) h 0 0 hz).eq_of_nhds]
  have hx : (standard a).e.symm z ∈ (standard a).T := (standard a).valid hz.2
  change (standard a).frame.read _ ((standard a).frame.write _ (Pi.single 0 1)) 0 = _
  rw [(standard a).frame.read_write hx,Pi.single_eq_same]

theorem standard_form (h : a.base ≤ b.base) (v : Column b.domain 1) :
    (standard a).transform (standard b) h v 0 = (a.substitution b h).pullForm (v 0) := by
  rw [Display.transform,act_apply,Fin.sum_univ_one]
  apply Bidegree.evaluate_ext
  intro z hz
  rw [eval_times,entries_one a b h hz,one_smul]
  rfl

theorem field_one {Ω : Opens (H n)} {f : Scalar Ω} (hf : ∀ z ∈ Ω,f.val z = 1)
    (v : Field (Current Ω) n) : currentField f v = v := by
  apply action_ext
  intro φ w
  have e : scaleTest f φ = φ := by
    apply TestFunction.ext
    intro z
    rw [scaleTest_apply]
    by_cases hz : z ∈ Ω
    · rw [hf _ hz,one_mul]
    rw [φ.zero_on_compl hz,Pi.zero_apply,mul_zero]
  rw [action_currentField,testField,TensorProduct.map_tmul,ContinuousLinearMap.coe_coe,e]
  rfl

theorem standard_current (h : a.base ≤ b.base) (v : DistributionColumn b.domain 1) :
    (standard a).transformCurrent (standard b) h v 0 = a.pullDistribution b h (v 0) := by
  rw [Display.transformCurrent_apply,Fin.sum_univ_one,field_one (fun _ hz ↦ entries_one a b h hz)]
  rfl

theorem pull_conj (h : a.base ≤ b.base) (S : Field (Current b.domain) b.dim) :
    a.pullDistribution b h (barField (barCurrent b.domain) S) =
      barField (barCurrent a.domain) (a.pullDistribution b h S) := by
  rw [Display.pullDistribution,LinearMap.comp_apply,LinearMap.comp_apply,restrict_bar,transport_bar]

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
