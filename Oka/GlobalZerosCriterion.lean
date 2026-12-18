module

public import Oka.GlobalZerosDiscrete
public import Oka.ThickeningFunctions

/-! The principal global Nullstellensatz holds on a reduced Stein space precisely when the space is discrete. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B)
variable {J : Type} [Fintype J]

def Principal : Prop :=
  ∀ f g : Coeff S ⊤, (∀ y, Parameter.value D f y = 0 → Parameter.value D g y = 0) →
    ∃ n : ℕ, 0 < n ∧ f ∣ g ^ n

def AllFinite : Prop :=
  let _ := Adic.ring D
  ∀ ⦃J : Type⦄ [Fintype J] (f : J → Coeff S ⊤), (ideal f).radical = vanishingIdeal D f

def Nil : Prop := ∀ x : Coeff S ⊤, D.map ⊤ x = 0 → IsNilpotent x

theorem finite_implies (h : AllFinite D) : Principal D := by
  let _ := Adic.ring D
  intro f g hg
  have e : g ∈ (ideal (single f)).radical :=
    (h (single f)).ge (show g ∈ vanishingIdeal D (single f) from fun y hy => hg y (hy ()))
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp e
  obtain ⟨r,hr⟩ := (member_iff _ _).mp hn
  refine ⟨n+1,Nat.succ_pos _,r*g,?_⟩
  rw [pow_succ,hr,mul_comm r,mul_assoc]

theorem nil_needed (h : Principal D) : Nil D := by
  intro x hx
  obtain ⟨k,_,hk⟩ := h 0 x (fun _ _ => by simp [Parameter.value,Functions.val,hx])
  exact ⟨k,zero_dvd_iff.mp hk⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include b H
theorem principal_iff : Principal (unthick B) ↔ DiscreteTopology Y := by
  constructor
  · intro h
    by_contra e
    obtain ⟨f,g,k,t⟩ := counterexample b H e
    obtain ⟨n,_,hn⟩ := h f g k
    exact t n hn
  exact fun d f g h => ⟨1,one_pos,by rw [pow_one]; exact divide b H d f g h⟩

theorem reduced_all : AllFinite (unthick B) ↔ DiscreteTopology Y := by
  refine ⟨fun h => (principal_iff b H).mp (finite_implies _ h),?_⟩
  let _ := Adic.ring (unthick B)
  intro d
  unfold AllFinite
  dsimp only
  intro J _ f
  exact le_antisymm (radical_le _ _) ((discrete b H d f).ge.trans Ideal.le_radical)
end Oka.Grauert.GlobalZeros
