module

public import Oka.ProductCalculus
public import Oka.GlobalCoordinates

/-! The inverse continuity condition for concatenated coordinates on a product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable {j : Z ≃ₜ X × Y} {s : I → A.Global} {t : J → B.Global}
variable {w : I ⊕ J → C.Global}


structure Data (A : Functions X) (B : Functions Y) (C : Functions Z)
    (j : Z ≃ₜ X × Y) : Prop where
  fst : ∀ s : A.Global, ∃ u : C.Global, ∀ z, C.val u z = A.val s (j z).1
  snd : ∀ t : B.Global, ∃ u : C.Global, ∀ z, C.val u z = B.val t (j z).2
  calculus : C.Calculus
  rep : ∀ z : Z, ∀ {I J : Type} [Fintype I] [Fintype J]
    (s : I → A.Global) (t : J → B.Global),
    A.Represents s (j z).1 → B.Represents t (j z).2 →
    ∀ (D : Opens Z) (_ : z ∈ D) (v : Coeff C.R D),
      ∃ g : (I → ℂ) × (J → ℂ) → ℂ, AnalyticAt ℂ g (A.tuple s (j z).1,B.tuple t (j z).2) ∧
        ∀ᶠ y in 𝓝 z, ∀ hy : y ∈ D, C.ev ⟨y,hy⟩ v = g (A.tuple s (j y).1,B.tuple t (j y).2)

def L (I J : Type) [Fintype I] [Fintype J] := project (Sum.inl : I → I ⊕ J)
def R (I J : Type) [Fintype I] [Fintype J] := project (Sum.inr : J → I ⊕ J)

theorem parts {z y : I ⊕ J → ℂ} (h : L I J z = L I J y) (k : R I J z = R I J y) :
    z = y := funext (fun i => Sum.rec (motive := fun a => z a = y a)
      (congrFun h) (congrFun k) i)

def region (j : Z ≃ₜ X × Y) (U : Opens X) (V : Opens Y) : Opens Z :=
  ⟨j ⁻¹' ((U : Set X) ×ˢ (V : Set Y)),(U.isOpen.prod V.isOpen).preimage j.continuous⟩

theorem inverse (a : A.Coordinates s U) (b : B.Coordinates t V)
    (l : ∀ z, L I J (C.tuple w z) = A.tuple s (j z).1)
    (r : ∀ z, R I J (C.tuple w z) = B.tuple t (j z).2)
    (x : Z) (hx : x ∈ region j U V) (D : Z → Prop) (hd : ∀ᶠ z in 𝓝 x, D z) :
    ∀ᶠ z in 𝓝 (C.tuple w x), ∀ y ∈ region j U V, C.tuple w y = z → D y := by
  have h : {z | D (j.symm z)} ∈ 𝓝 ((j x).1,(j x).2) := by
    have e := j.symm.continuous.tendsto (j x)
    rw [j.symm_apply_apply] at e
    exact e.eventually hd
  rw [nhds_prod_eq,mem_prod_iff] at h
  obtain ⟨P,hP,Q,hQ,i⟩ := h
  have el := (L I J).continuous.tendsto (C.tuple w x)
  have er := (R I J).continuous.tendsto (C.tuple w x)
  rw [l] at el
  rw [r] at er
  filter_upwards [el.eventually (a.inverse _ hx.1 (· ∈ P) hP),
    er.eventually (b.inverse _ hx.2 (· ∈ Q) hQ)] with z hz hz' y hy he
  have hm : D (j.symm (j y)) := i (a := j y)
    ⟨hz _ hy.1 ((l y).symm.trans (congrArg (L I J) he)),
      hz' _ hy.2 ((r y).symm.trans (congrArg (R I J) he))⟩
  rwa [j.symm_apply_apply] at hm
end Oka.Grauert.Cartesian
