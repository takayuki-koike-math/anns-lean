module

public import ANNS.ChapterI.TorusAnnulus
public import ANNS.ChapterI.CircleHeightCell

/-! # I.8.11. A square presentation with a vertex, two edges and one face centered at the critical points -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

open CircleHeight

def turn (x : circle) : Circle :=
  unitPair x.val.2 x.val.1 ((add_comm _ _).trans x.property)

theorem continuous_turn : Continuous turn := by
  apply Continuous.subtype_mk
  have h : (fun x : circle ↦ (⟨x.val.2,x.val.1⟩ : ℂ)) =
      (fun x : circle ↦ (x.val.2:ℂ) + x.val.1 * Complex.I) := by
    funext x; apply Complex.ext <;> simp
  rw [h]
  fun_prop

def turnHomeo : circle ≃ₜ Circle where
  toFun := turn
  invFun z := ⟨((z:ℂ).im,(z:ℂ).re),by
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    simp [circle,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]⟩
  left_inv _ := rfl
  right_inv z := Circle.ext (Complex.ext rfl rfl)
  continuous_toFun := continuous_turn
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def twist : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1,p.1*p.2)
  invFun p := (p.1,p.1⁻¹*p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def cells : circle × circle ≃ₜ torus :=
  (turnHomeo.prodCongr turnHomeo).trans (twist.trans torusHomeomorph)

def vertex : circle := ⟨south,by norm_num [south,circle]⟩
def middle : circle := ⟨CircleHeight.north,by norm_num [CircleHeight.north,circle]⟩

theorem cells_formula (a b : circle) :
    (cells (a,b)).val =
      ((2 + (a.val.2*b.val.2-a.val.1*b.val.1))*a.val.2,
       (2 + (a.val.2*b.val.2-a.val.1*b.val.1))*a.val.1,
       a.val.2*b.val.1+a.val.1*b.val.2) := by
  change revolve (turn a,turn a * turn b) = _
  simp only [revolve,Circle.coe_mul,Complex.mul_re,Complex.mul_im]
  rfl

theorem cell_centers :
    (cells (vertex,vertex)).val = (-3,0,0) ∧
    (cells (vertex,middle)).val = (-1,0,0) ∧
    (cells (middle,vertex)).val = (1,0,0) ∧
    (cells (middle,middle)).val = (3,0,0) := by
  norm_num [cells_formula,vertex,middle,south,CircleHeight.north]

theorem oneCells_bounds (x : circle) :
    (cells (vertex,x)).val.1 ≤ -1 ∧ (cells (x,vertex)).val.1 ≤ 1 := by
  simp only [cells_formula,vertex,south]
  constructor <;> nlinarith [(CircleHeight.bounds x.property).2,sq_nonneg (x.val.2-1)]

abbrev Edge := ↥(Icc (-1:ℝ) 1)
abbrev Interior := ↥(Ioo (-1:ℝ) 1)
def square (p : Edge × Edge) : torus :=
  cells (CircleHeight.attach p.1,CircleHeight.attach p.2)

theorem square_quotient : IsQuotientMap square := by
  apply IsQuotientMap.of_surjective_continuous
  · exact cells.surjective.comp (attach_quotient.surjective.prodMap attach_quotient.surjective)
  · exact cells.continuous.comp (attach_quotient.continuous.prodMap attach_quotient.continuous)

theorem square_interior (s t : Interior) :
    square (⟨s.val,⟨s.property.1.le,s.property.2.le⟩⟩,
      ⟨t.val,⟨t.property.1.le,t.property.2.le⟩⟩) =
      cells (⟨(openCell s).val,(openCell s).property.1⟩,⟨(openCell t).val,(openCell t).property.1⟩) :=
  rfl

theorem opposite_edges (t : Edge) :
    square (⟨-1,by simp⟩,t) = cells (vertex,CircleHeight.attach t) ∧
    square (⟨1,by simp⟩,t) = cells (vertex,CircleHeight.attach t) ∧
    square (t,⟨-1,by simp⟩) = cells (CircleHeight.attach t,vertex) ∧
    square (t,⟨1,by simp⟩) = cells (CircleHeight.attach t,vertex) := by
  simp only [square,endpoints.1,endpoints.2,vertex,and_self]

end ANNS.TorusHeight
