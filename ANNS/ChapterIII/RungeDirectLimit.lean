module

public import ANNS.ChapterIII.RungeMeromorphicAlgebra
public import ANNS.ChapterIII.OhsawaSectionSystem

/-! # ANNS III.2.179. The direct limit of sections with increasing pole bounds -/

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

variable (hJ : Effective J)

abbrev PoleSpace (J : Cartier.Divisor R) (i : ℕ) := O (J^i) ⊤

def increase (i j : ℕ) (h : i ≤ j) : PoleSpace J i →+ PoleSpace J j where
  toFun s := ⟨s.val,allows_larger hJ h s.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem increase_val {i j : ℕ} (h : i ≤ j) (s : PoleSpace J i) :
    (increase hJ i j h s).val = s.val := rfl

instance directed : DirectedSystem (PoleSpace J) (fun i j h => ⇑(increase hJ i j h)) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

abbrev PoleLimit := AddCommGroup.DirectLimit (PoleSpace J) (increase hJ)

def includePole (i : ℕ) : PoleSpace J i →+ PoleLimit hJ :=
  AddCommGroup.DirectLimit.of (PoleSpace J) (increase hJ) i

theorem include_increase {i j : ℕ} (h : i ≤ j) (s : PoleSpace J i) :
    includePole hJ j (increase hJ i j h s) = includePole hJ i s :=
  AddCommGroup.DirectLimit.of_f (G:=PoleSpace J) (f:=increase hJ) h s

theorem exists_stage (x : PoleLimit hJ) : ∃ i s,includePole hJ i s = x :=
  by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i s => exact ⟨i,s,rfl⟩

def meromorphic : PoleLimit hJ →+ M R ⊤ :=
  AddCommGroup.DirectLimit.lift (PoleSpace J) (increase hJ) (M R ⊤)
    (fun i => (Twist.sections (J^i) ⊤).subtype.toAddMonoidHom) (by intros; rfl)

theorem meromorphic_include (i : ℕ) (s : PoleSpace J i) :
    meromorphic hJ (includePole hJ i s) = s.val := by
  rw [meromorphic,includePole,AddCommGroup.DirectLimit.lift_of]
  rfl

theorem meromorphic_injective : Injective (meromorphic hJ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨i,s,rfl⟩ := exists_stage hJ z
  rw [meromorphic_include] at hz
  rw [show s = 0 from Subtype.ext hz,map_zero]

theorem meromorphic_range {s : M R ⊤} :
    s ∈ range (meromorphic hJ) ↔ ∃ i : ℕ,Allows (J^i) s := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨i,t,rfl⟩ := exists_stage hJ z
    rw [meromorphic_include]
    exact ⟨i,t.property⟩
  rintro ⟨i,hi⟩
  exact ⟨includePole hJ i ⟨s,hi⟩,meromorphic_include hJ i _⟩

end ANNS.ChapterIII.CurveRunge
