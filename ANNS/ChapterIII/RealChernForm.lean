module

public import ANNS.ChapterIII.LineDdc
public import ANNS.ChapterIII.RealForms

/-! # ANNS III.2.21. The coefficient i/(2π) and real forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

open scoped ComplexConjugate

def chernScale : ℂ := Complex.I / (2 * (Real.pi : ℂ))

theorem chernScale_conj : conj chernScale = -chernScale := by
  simp [chernScale,map_ofNat,neg_div]

theorem normalized_real {v : Local U} (hv : cbar U v = -v) :
    cbar U (chernScale • v) = chernScale • v := by
  rw [cbar_smul,chernScale_conj,hv]
  exact neg_smul_neg _ _

theorem dc_total {v : Local U} (hv : v ∈ degree U 0 0) :
    dc (direction U) v ∈ totalDegree U 1 := by
  change dcScale • (onForms U .hol v - onForms U .anti v) ∈ _
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (total_mem (hol_shift _ hv) rfl) (total_mem (anti_shift _ hv) rfl))

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
