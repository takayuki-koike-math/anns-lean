module

public import ANNS.ChapterIII.RungePoleBounds

/-! # ANNS III.2.179. A concrete algebra of restrictions of global meromorphic functions -/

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

/-- Restrict a global meromorphic function with prescribed pole bound to an open
where it coincides with the image of a holomorphic section. -/
def Represented (J : Cartier.Divisor R) (W : Opens R.space) (m : ℕ) (g : W → ℂ) : Prop :=
  ∃ (s : O (J^m) ⊤) (a : Sections R.space W),
    res le_top s.val = incl R W a ∧ ∀ x, R.value x a = g x

variable {g k : W → ℂ} {i j : ℕ}

theorem Represented.mono (h : Represented J W i g) (hJ : Effective J) (hij : i ≤ j) :
    Represented J W j g := by
  obtain ⟨s,a,h1,h2⟩ := h
  exact ⟨⟨s.val,allows_larger hJ hij s.property⟩,a,h1,h2⟩

theorem Represented.add (h : Represented J W i g) (l : Represented J W i k) :
    Represented J W i (g+k) := by
  obtain ⟨s,a,h1,h2⟩ := h
  obtain ⟨t,b,k1,k2⟩ := l
  refine ⟨s+t,a+b,?_,fun x => ?_⟩
  · change res le_top (s.val + t.val) = _
    rw [map_add,h1,k1,map_add]
  rw [map_add,h2,k2];rfl

theorem Represented.mul (h : Represented J W i g) (l : Represented J W j k) :
    Represented J W (i+j) (g*k) := by
  obtain ⟨s,a,h1,h2⟩ := h
  obtain ⟨t,b,k1,k2⟩ := l
  have ht : Allows (J^(i+j)) (s.val*t.val) := by
    rw [pow_add]; exact allows_product s.property t.property
  refine ⟨⟨s.val*t.val,ht⟩,a*b,?_,fun x => ?_⟩
  · exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) h1 k1).trans (map_mul _ _ _).symm)
  rw [map_mul,h2,k2];rfl

theorem scalar (J : Cartier.Divisor R) (W : Opens R.space) (c : ℂ) :
    Represented J W 0 (fun _ => c) := by
  let s : O (J^0) ⊤ := ⟨1,allows_power_zero J⟩
  refine ⟨R.scalar c • s,cut le_top (R.scalar c),?_,fun x => ?_⟩
  · change res le_top (incl R ⊤ (R.scalar c) * 1) = _
    rw [mul_one,incl_cut]
  exact (LocRingSpC.value_res le_top _ x).trans ((R.residueEquiv x.val).symm_apply_apply _)

def algebra (hJ : Effective J) (W : Opens R.space) : Subalgebra ℂ (W → ℂ) where
  carrier := {g | ∃ m,Represented J W m g}
  zero_mem' := ⟨0,scalar J W 0⟩
  one_mem' := ⟨0,scalar J W 1⟩
  algebraMap_mem' c := ⟨0,scalar J W c⟩
  add_mem' := by
    rintro f k ⟨m,h⟩ ⟨n,l⟩
    exact ⟨max m n,(h.mono hJ (le_max_left _ _)).add (l.mono hJ (le_max_right _ _))⟩
  mul_mem' := by
    rintro f k ⟨m,h⟩ ⟨n,l⟩
    exact ⟨_,h.mul l⟩

end ANNS.ChapterIII.CurveRunge
