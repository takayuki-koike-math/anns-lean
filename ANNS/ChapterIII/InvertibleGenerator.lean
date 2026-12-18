module

public import ANNS.ChapterIII.ExtendedGenerators
public import ANNS.ChapterIII.DivisorGlobalIdeal
public import ANNS.ChapterIII.FrameMatching

/-! # ANNS III.2.71. The image of 1 under a rank-one frame generates on all smaller opens. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open LocalEquation Fractions Twist Along
open scoped nonZeroDivisors

namespace IdealFrame

open ANNS.ChapterII.Ringed.Descent Descent.Frame

variable (e : Frame (X := R.space.toRingedSpace) I.asModule U)

def equation : Sections R.space U := (show I.onOpen U from vec e le_rfl 1).val

theorem equation_mem : equation e ∈ I.onOpen U :=
  (show I.onOpen U from vec e le_rfl 1).property

theorem restrict (i : V ≤ U) : cut i (equation e) =
    (show I.onOpen V from vec e i 1).val := by
  have he := vec_res e le_rfl i 1
  rw [map_one] at he
  exact congrArg (fun t : I.onOpen V ↦ t.val) he.symm

theorem formula (i : V ≤ U) (s : Sections R.space V) :
    (show I.onOpen V from vec e i s).val = cut i (equation e) * s := by
  rw [restrict,mul_comm]
  have he := map_smul (vec e i) s 1
  rw [smul_eq_mul,mul_one] at he
  exact congrArg (fun t : I.onOpen V ↦ t.val) he

theorem cancel (i : V ≤ U) (s : Sections R.space V) (hs : cut i (equation e) * s = 0) :
    s = 0 := by
  have he : vec e i s = 0 := Subtype.ext ((formula e i s).trans hs)
  rw [← val_vec e i s,he,map_zero]

theorem divides (i : V ≤ U) (s : Sections R.space V) (hs : s ∈ I.onOpen V) :
    cut i (equation e) ∣ s := by
  let t : I.onOpen V := ⟨s,hs⟩
  exact ⟨val e i t,(congrArg (fun u : I.onOpen V ↦ u.val) (vec_val e i t)).symm.trans
    (formula e i _)⟩

end IdealFrame

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
