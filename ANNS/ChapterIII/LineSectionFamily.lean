module

public import ANNS.ChapterIII.LineEulerCharacteristic
public import ANNS.ChapterIII.SectionOrder
public import ANNS.ChapterIII.LocalDivision

/-! # ANNS III.2, (197). Local equations of a global section of a line sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open QuotientCoherence (germAt germAt_res)
open Descent.Frame (sec resR resM)
open Along LocalEquation
namespace Section
variable {M : Mod R} (c : Framing M) (s : sec M ⊤)

theorem covers (x : R.space) : ∃ i : c.I,x ∈ c.family i :=
  Opens.mem_iSup.mp (show x ∈ iSup c.family by rw [c.total]; exact trivial)

def localValue (i : c.I) : Sections R.space (c.family i) :=
  Frame.val (c.frame i) le_rfl (resM le_top s)

variable {W : Opens R.space} {i j : c.I}

theorem restrict (a : W ≤ c.family i) :
    cut a (localValue c s i) = Frame.val (c.frame i) a (resM le_top s) := by
  change resR a (Frame.val (c.frame i) le_rfl (resM le_top s)) = _
  rw [← Frame.val_res,res_comp]

theorem transition (a : W ≤ c.family i) (b : W ≤ c.family j) :
    cut a (localValue c s i) =
      (Frame.trans (c.frame i) (c.frame j) a b).val * cut b (localValue c s j) := by
  rw [restrict,restrict]
  change _ = Frame.val (c.frame i) a (Frame.vec (c.frame j) b 1) * _
  rw [mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,Frame.vec_val]

theorem local_assoc {x : R.space} (a : x ∈ c.family i) (b : x ∈ c.family j) :
    Associated (germAt R a (localValue c s i)) (germAt R b (localValue c s j)) := by
  let V := c.family i ⊓ c.family j
  have v : x ∈ V := ⟨a,b⟩
  have l : V ≤ c.family i := inf_le_left
  have r : V ≤ c.family j := inf_le_right
  have he := congrArg (germAt R v) (transition c s l r)
  rw [map_mul,germ_cut,germ_cut] at he
  rw [he]
  exact associated_unit_mul_left _ _ (IsUnit.map _ (Units.isUnit _))

def equations : Along.Family R where
  germ x := germAt R (covers c x).choose_spec (localValue c s (covers c x).choose)
  local_eq x := by
    obtain ⟨i,hi⟩ := covers c x
    exact ⟨c.family i,hi,localValue c s i,fun p => local_assoc c s _ _⟩

theorem germ_assoc (p : c.family i) :
    Associated ((equations c s).germ p.val) (germAt R p.property (localValue c s i)) :=
  local_assoc c s _ _

end Section

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex