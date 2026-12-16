module

public import Oka.SupportCardBound

/-! Pairs over the same point cannot be distinguished by quotient sections exactly when finitely many generators agree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


def same (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) : Set (X × X) :=
  {z | (z.1 ∈ Z ∧ z.2 ∈ Z) ∧ f z.1 = f z.2}

def Agree (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) (x y : X) : Prop :=
  ∀ (V : Opens Y) (i : x ∈ pre f V) (j : y ∈ pre f V) (hx : x ∈ Z) (hy : y ∈ Z)
    (t : Sec (QuotientSheaf A Z) (pre f V)),
      value ⟨x,i⟩ hx t = value ⟨y,j⟩ hy t

def pairs (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) : Set (X × X) :=
  {z | z ∈ same f Z ∧ Agree A f Z z.1 z.2}

theorem finite_test (g : Map A B f) (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType)
    (p : Y) : ∃ (V : Opens Y) (_ : p ∈ V) (I : Type) (_ : Fintype I)
      (s : I → Sec (QuotientSheaf A Z) (pre f V)),
      ∀ (x y : pre f V) (hx : x.val ∈ Z) (hy : y.val ∈ Z), f x = f y →
        (Agree A f Z x y ↔ ∀ i, value x hx (s i) = value y hy (s i)) := by
  obtain ⟨V,hv,I,fi,s,hs⟩ := SupportedFibres.generators_near g ht p
  refine ⟨V,hv,I,fi,s,?_⟩
  intro x y hx hy e
  refine ⟨fun h i => h V _ _ hx hy (s i),?_⟩
  intro h W ix iy _ _ t
  let l : V ⊓ W ≤ V := inf_le_left
  let r : V ⊓ W ≤ W := inf_le_right
  obtain ⟨D,k,hd,a,ha⟩ := hs (f x) _ l (rst _ (pre_le f r) t) ⟨x.property,ix⟩
  rw [rst_rst] at ha
  have eq (z : pre f D) (hz : z.val ∈ Z) :
      value ⟨z.val,pre_le f (k.trans r) z.property⟩ hz t =
        ∑ i, B.ev ⟨f z,z.property⟩ (a i) *
          value ⟨z.val,pre_le f (k.trans l) z.property⟩ hz (s i) := by
    have H := congrArg (Remmert.eval z hz) ha
    rw [map_sum] at H
    rw [← value_res (pre_le f (k.trans r)) z hz t]
    refine H.symm.trans (Finset.sum_congr rfl (fun i _ => ?_))
    change value z hz _ = _
    rw [value_smul,g.ev,value_res]
  have d : f y ∈ D := e ▸ hd
  refine (eq ⟨x.val,hd⟩ hx).trans (Eq.trans ?_ (eq ⟨y.val,d⟩ hy).symm)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (congrArg (fun z : D => B.ev z (a i)) (Subtype.ext e)) (h i)
end Oka.Grauert.FibrePairs
