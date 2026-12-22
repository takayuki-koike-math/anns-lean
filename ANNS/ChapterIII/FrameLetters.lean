module

public import ANNS.ChapterIII.PairedRealCoordinates
public import ANNS.ChapterIII.PositiveForms
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-! # ANNS III.2.96. Evaluation of complex cotangent letters on an arbitrary real frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

/-- Both arguments are explicit to distinguish a real vector from its
complexified covector. The first variable is complex linear. -/
def evalOne (v : H n) : Letters n →ₗ[ℂ] ℂ where
  toFun u := splitHol n u ⬝ᵥ v + splitAnti n u ⬝ᵥ conj v
  map_add' u w := by
    simp only [map_add,add_dotProduct]
    abel
  map_smul' c u := by
    simp only [map_smul,smul_dotProduct,smul_add,RingHom.id_apply]

def rows (v : Fin d → H n) : Letters n →ₗ[ℂ] H d :=
  LinearMap.pi (fun i ↦ evalOne (v i))

theorem rows_apply (v : Fin d → H n) (u : Letters n) (i : Fin d) :
    rows v u i = evalOne (v i) u := rfl

theorem hol (u v : H n) : evalOne v (letter .hol u) = u ⬝ᵥ v := by
  have h : splitHol n (letter .hol u) = u := funext fun _ ↦ Fin.append_left ..
  have h' : splitAnti n (letter .hol u) = 0 := funext fun _ ↦ Fin.append_right ..
  simp [evalOne,h,h']

theorem anti (u v : H n) : evalOne v (letter .anti u) = u ⬝ᵥ conj v := by
  have h : splitHol n (letter .anti u) = 0 := funext fun _ ↦ Fin.append_left ..
  have h' : splitAnti n (letter .anti u) = u := funext fun _ ↦ Fin.append_right ..
  simp [evalOne,h,h']

def evalReal (u : Letters n) : H n →ₗ[ℝ] ℂ where
  toFun v := evalOne v u
  map_add' v w := by
    simp only [evalOne,LinearMap.coe_mk,AddHom.coe_mk,map_add,dotProduct_add]
    abel
  map_smul' c v := by
    have he : conj (c • v) = c • conj v := by
      funext i
      simp [Pi.smul_apply,real_smul]
    simp only [evalOne,LinearMap.coe_mk,AddHom.coe_mk,he,dotProduct_smul,
      RingHom.id_apply,smul_add]

end ANNS.ChapterIII.Bidegree.Frame
