module

public import ANNS.ChapterI.L2Translations
public import ANNS.ChapterI.CircleDerivativeDecomposition
public import Mathlib.MeasureTheory.Group.Integral

/-! # Actual circle translations commute with maximal weak derivatives

The Fourier multiplier for translation is derived from the actual Haar integral,
then used to prove invariance of every maximal weak derivative graph.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem fourier_point_add (n : ℤ) (x y : AddCircle (2*Real.pi)) :
    fourier n (x+y)=fourier n x*fourier n y := by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem circle_shift_fourier (t : AddCircle (2*Real.pi)) (u : CircleL2) (n : ℤ) :
    fourierCoeff (L2Translations.shift AddCircle.haarAddCircle t u) n=
      fourier (-n) t*fourierCoeff u n := by
  rw [fourierCoeff_congr_ae (L2Translations.shift_ae _ t u)]
  unfold fourierCoeff
  rw [← integral_add_left_eq_self (fun x : AddCircle (2*Real.pi) ↦ fourier (-n) x • u (-t+x)) t]
  simp only [neg_add_cancel_left,fourier_point_add,smul_eq_mul,mul_assoc]
  exact integral_const_mul _ _

theorem zeroFourier_coefficient (u : CircleL2) (n : ℤ) :
    coefficient 0 (zeroFourierEquiv.symm u) n=fourierCoeff u n := by
  have h := toCircleL2_coefficient 0 (zeroFourierEquiv.symm u) n
  change fourierCoeff (zeroFourierEquiv (lower (Nat.zero_le 0) (zeroFourierEquiv.symm u))) n=_ at h
  rw [lower_self,LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

theorem weakCircleDerivative_shift {m : ℕ} {u v : CircleL2}
    (h : HasWeakCircleDerivative m u v) (t : AddCircle (2*Real.pi)) :
    HasWeakCircleDerivative m (L2Translations.shift AddCircle.haarAddCircle t u)
      (L2Translations.shift AddCircle.haarAddCircle t v) := by
  rw [weakCircleDerivative_iff_coefficient] at h ⊢
  intro n
  simp only [zeroFourier_coefficient,circle_shift_fourier]
  have hn := h n
  simp only [zeroFourier_coefficient] at hn
  calc
    _=fourier (-n) t*(((n : ℂ)*Complex.I)^m*fourierCoeff u n) := by ring
    _=_ := by rw [hn]

theorem circleDerivative_closed (m : ℕ) : (circleDerivative m).IsClosed := by
  change IsClosed ((circleDerivative m).graph : Set (CircleL2 × CircleL2))
  have he : ((circleDerivative m).graph : Set (CircleL2 × CircleL2))=
      ⋂ f : smoothCircle,{p | inner ℂ (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f.val) p.2=
        (-1 : ℂ)^m*inner ℂ
          (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothDerivative m f).val) p.1} := by
    ext ⟨u,v⟩
    simp only [mem_iInter,mem_ofPred_eq]
    exact circleDerivative_graph m u v
  rw [he]
  exact isClosed_iInter (fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop))

end ANNS.CircleSobolev
