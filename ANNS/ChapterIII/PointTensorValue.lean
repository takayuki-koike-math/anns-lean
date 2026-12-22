module

public import ANNS.ChapterIII.LineEulerCharacteristic
public import ANNS.ChapterIII.KodairaCoordinateIdeal
public import ANNS.ChapterIII.VanishingCongruence
public import ANNS.ChapterII.RingedTwistFlat

/-! # ANNS III.2, (197). The image of the tensor product with a point ideal vanishes in the fibre -/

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

open Descent.Frame (sec resR resM)
open DefiningIdeal KodairaEmbedding
variable {M : Mod R} {U V W : Opens R.space} (x : R.space)

namespace Fiber

abbrev kernelSheaf (M : Mod R) := (vanishing R {x}).tensorWith M
abbrev cut (M : Mod R) : kernelSheaf x M ⟶ M := (vanishing R {x}).multiply M
abbrev sheaf (M : Mod R) := cokernel (cut x M)
abbrev project (M : Mod R) : M ⟶ sheaf x M := cokernel.π (cut x M)
abbrev pi (s : sec M U) : sec (sheaf x M) U := (project x M).val.app (op U) s

variable (e : Frame M V)

def Vanishes (U : Opens R.space) (u : sec (kernelSheaf x M) U) : Prop :=
  ∀ (W : Opens R.space) (i : W ≤ U) (k : W ≤ V) (hx : x ∈ W),
    R.value (U:=W) ⟨x,hx⟩ (Frame.val e k ((cut x M).val.app (op W) (resM i u))) = 0

theorem value_zero (k : U ≤ V) (hx : x ∈ U) (t : sec (kernelSheaf x M) U) :
    R.value (U:=U) ⟨x,hx⟩ (Frame.val e k ((cut x M).val.app (op U) t)) = 0 := by
  let J := vanishing R {x}
  have ha (T : Opens R.space) (a b : sec (kernelSheaf x M) T)
      (h : Vanishes x e T a) (h' : Vanishes x e T b) : Vanishes x e T (a+b) := by
    intro W i j hw
    rw [res_add,map_add,map_add,map_add,h W i j hw,h' W i j hw,zero_add]
  have hp (T : Opens R.space) (f : sec J.asModule T) (v : sec M T) :
      Vanishes x e T (RankDescent.pureTensor f v) := by
    intro W i j hw
    have hc : (cut x M).val.app (op T) (RankDescent.pureTensor f v) =
        J.sectionScalar f • v := J.multiply_pure M f v
    have hh : R.value (U:=W) ⟨x,hw⟩ (resR (X:=R.space.toRingedSpace) i (J.sectionScalar f)) = 0 :=
      (vanishing_iff _).mp (J.res_mem (homOfLE i) (s:=J.sectionScalar f) f.property) ⟨x,hw⟩ rfl
    rw [map_res,hc,res_smul,map_smul,smul_eq_mul,map_mul,hh,zero_mul]
  have hr {T W : Opens R.space} (i : W ≤ T) (v : sec (kernelSheaf x M) T)
      (hv : Vanishes x e T v) : Vanishes x e W (resM i v) := by
    intro D j l hd
    rw [res_comp]
    exact hv D (j.trans i) l hd
  obtain ⟨D,i,hd,hh⟩ := local_induction (M:=J.asModule) (N:=M)
    (Vanishes x e) ha hp hr t hx
  have ht := hh D le_rfl (i.trans k) hd
  rw [res_comp,map_res,Frame.val_res e k i] at ht
  exact (value_res (R:=R) i _ ⟨x,hd⟩).symm.trans ht

end Fiber

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex