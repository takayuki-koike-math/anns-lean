module

public import Oka.FiniteSections

/-! Local linear systems over a sheaf of rings, with explicit restriction maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}

abbrev Sec (M : SheafOfModules R) (U : Opens Y) := M.val.obj (op U)
abbrev Coeff (R : TopCat.Sheaf RingCat (TopCat.of Y)) (U : Opens Y) := R.obj.obj (op U)
abbrev ρ (R : TopCat.Sheaf RingCat (TopCat.of Y)) (i : V ≤ U) : Coeff R U →+* Coeff R V :=
  (R.obj.map (homOfLE i).op).hom

variable (M : SheafOfModules R)

abbrev rst (i : V ≤ U) (s : Sec M U) : Sec M V := res M (homOfLE i) s

@[simp] theorem rst_rst (i : W ≤ V) (j : V ≤ U) (s : Sec M U) :
    rst M i (rst M j s) = rst M (i.trans j) s := by
  unfold rst res
  rw [← M.val.map_comp_apply]
  rfl

@[simp] theorem rr (i : W ≤ V) (j : V ≤ U) (a : Coeff R U) :
    ρ R i (ρ R j a) = ρ R (i.trans j) a :=
  rst_rst (SheafOfModules.unit R) i j a

@[simp] theorem rst_id (s : Sec M U) : rst M le_rfl s = s := by
  change M.val.map (𝟙 (op U)) _ = _
  simp

@[simp] theorem ρ_id (a : Coeff R U) : ρ R le_rfl a = a := rst_id (SheafOfModules.unit R) a

@[simp] theorem rst_smul (i : V ≤ U) (a : Coeff R U) (s : Sec M U) :
    rst M i (a • s) = ρ R i a • rst M i s := by
  exact M.val.map_smul _ _ _

@[simp] theorem rst_zero (i : V ≤ U) : rst M i 0 = 0 := map_zero _

@[simp] theorem rst_sum (i : V ≤ U) (A : Finset I) (s : I → Sec M U) :
    rst M i (∑ k ∈ A, s k) = ∑ k ∈ A, rst M i (s k) := by
  unfold rst res
  rw [map_sum]

def Equation [Fintype I] (s : I → Sec M U) (i : V ≤ U) (a : I → Coeff R V) : Prop :=
  (∑ k, a k • rst M i (s k)) = 0

theorem Equation.restrict [Fintype I] {s : I → Sec M U} {i : V ≤ U} {a : I → Coeff R V}
    (h : Equation M s i a) (j : W ≤ V) :
    Equation M s (j.trans i) (fun k => ρ R j (a k)) := by
  unfold Equation at *
  have he := congrArg (rst M j) h
  simpa only [rst_sum,rst_smul,rst_rst,rst_zero] using he

/-- Finite generators for the solution sheaf of a system P in I unknowns. -/
def Solved (R : TopCat.Sheaf RingCat (TopCat.of Y)) (U : Opens Y) (p : Y) (I : Type)
    (P : ∀ {W : Opens Y}, W ≤ U → (I → Coeff R W) → Prop) : Prop :=
  ∃ (V : Opens Y) (i : V ≤ U) (_ : p ∈ V) (L : Type) (_ : Fintype L)
      (G : L → I → Coeff R V), (∀ l, P i (G l)) ∧
    ∀ (W : Opens Y) (j : W ≤ V) (a : I → Coeff R W), P (j.trans i) a →
      ∀ q ∈ W, ∃ (T : Opens Y) (k : T ≤ W), q ∈ T ∧
        ∃ b : L → Coeff R T, ∀ u, (∑ l, b l * ρ R (k.trans j) (G l u)) = ρ R k (a u)

end Oka.Transfer
