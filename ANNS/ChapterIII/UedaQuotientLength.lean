module

public import ANNS.ChapterIII.UedaRealAction
public import ANNS.ChapterIII.UedaIntegralKernel

/-! # ANNS III.2.204. Distance to the identity from actual integral translates in cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (φ : Class X ℝ →ₗ[ℝ] E) (D : ℝ)

/-- Quotient by the image of integral cohomology, measured in chosen real coordinates. -/
def orbitLength (x : Class X ℝ) : ℝ :=
  sInf (Set.range fun k : Class X ℤ => ‖φ (x + onClass X integral k)‖)

def Larger (D : ℝ) : Prop := ∀ x, orbitLength φ x < D

def lengths (z : Class X Torus) : Set ℝ :=
  {r | ∃ x : Class X ℝ, onClass X turn x = z ∧ ‖φ x‖ = r}

/-- Off the real image use the separately chosen distance between components. -/
def quotientLength (z : Class X Torus) : ℝ :=
  if z ∈ Set.range (onClass X turn) then sInf (lengths φ z) else D

def quotientDistance (x y : Class X Torus) : ℝ := quotientLength φ D (y - x)

theorem lengths_lower (z : Class X Torus) : 0 ∈ lowerBounds (lengths φ z) := by
  rintro _ ⟨x,_,rfl⟩
  exact norm_nonneg _

theorem lengths_eq (x : Class X ℝ) :
    lengths φ (onClass X turn x) =
      Set.range (fun k : Class X ℤ => ‖φ (x + onClass X integral k)‖) := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨k,rfl⟩ := (same_image x y).mp h
    exact ⟨k,rfl⟩
  rintro ⟨k,rfl⟩
  exact ⟨_,(same_image x _).mpr ⟨k,rfl⟩,rfl⟩

theorem quotient_image (x : Class X ℝ) :
    quotientLength φ D (onClass X turn x) = orbitLength φ x := by
  rw [quotientLength,ite_eq_left (Set.mem_range_self x),lengths_eq,orbitLength]

theorem quotient_outside {z : Class X Torus} (h : z ∉ Set.range (onClass X turn)) :
    quotientLength φ D z = D := ite_eq_right h

theorem quotient_le (x : Class X ℝ) :
    quotientLength φ D (onClass X turn x) ≤ ‖φ x‖ := by
  rw [quotientLength,ite_eq_left (Set.mem_range_self x)]
  exact csInf_le ⟨0,lengths_lower φ _⟩ ⟨x,rfl,rfl⟩

theorem orbit_nonneg (x : Class X ℝ) : 0 ≤ orbitLength φ x := by
  rw [orbitLength,← lengths_eq]
  exact le_csInf ⟨_,x,rfl,rfl⟩ (lengths_lower φ _)

variable {φ D}

theorem Larger.pos (h : Larger φ D) : 0 < D :=
  lt_of_le_of_lt (orbit_nonneg φ 0) (h 0)

theorem Larger.bound (h : Larger φ D) (z : Class X Torus) : quotientLength φ D z ≤ D := by
  by_cases e : z ∈ Set.range (onClass X turn)
  · obtain ⟨x,rfl⟩ := e
    rw [quotient_image]
    exact (h x).le
  rw [quotient_outside _ _ e]

theorem quotient_nonneg (h : Larger φ D) (z : Class X Torus) : 0 ≤ quotientLength φ D z := by
  by_cases e : z ∈ Set.range (onClass X turn)
  · obtain ⟨x,rfl⟩ := e
    rw [quotient_image]
    exact orbit_nonneg _ _
  rw [quotient_outside _ _ e]
  exact h.pos.le

variable (φ D)

theorem quotient_zero : quotientLength φ D 0 = 0 := by
  have h := quotient_le φ D 0
  rw [map_zero,map_zero,norm_zero] at h
  have h' := orbit_nonneg φ 0
  rw [← quotient_image φ D,map_zero] at h'
  exact h.antisymm h'

theorem quotient_neg (z : Class X Torus) :
    quotientLength φ D (-z) = quotientLength φ D z := by
  have e : -z ∈ Set.range (onClass X turn) ↔ z ∈ Set.range (onClass X turn) := by
    constructor
    · rintro ⟨x,h⟩
      exact ⟨-x,by rw [map_neg,h,neg_neg]⟩
    rintro ⟨x,rfl⟩
    exact ⟨-x,map_neg _ _⟩
  have h : lengths φ (-z) = lengths φ z := by
    apply Set.ext
    intro a
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨-x,by rw [map_neg,h,neg_neg],by rw [map_neg,norm_neg]⟩
    rintro ⟨x,h,rfl⟩
    exact ⟨-x,by rw [map_neg,h],by rw [map_neg,norm_neg]⟩
  simp only [quotientLength,e,h]

theorem distance_add_left (x y z : Class X Torus) :
    quotientDistance φ D (z+x) (z+y) = quotientDistance φ D x y := by
  rw [quotientDistance,quotientDistance,add_sub_add_left_eq_sub]

theorem distance_comm (x y : Class X Torus) :
    quotientDistance φ D x y = quotientDistance φ D y x := by
  rw [quotientDistance,quotientDistance,← neg_sub x y,quotient_neg]

end ANNS.ChapterIII.UedaEstimate.Cech

