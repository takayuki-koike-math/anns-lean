module

public import Oka.LocalDimensionUniform

/-! Pointwise estimates on the dimension of actual higher direct image stalks, including the zero module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension StalkRing RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}
variable {P Q : IdealFamily.Ideals R} {c : ℂ →+* Coeff R ⊤}

variable (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B)
  (c : ℂ →+* Coeff R ⊤) (r : ℂ →+* Coeff S ⊤)
  (h : ProperSupport f M) (s : SeparatedOnSupport f M) (m : Coherent R M)
include a b h s m

theorem higher_stalk (hy : y ∈ moduleSupport (((direct u.σ).rightDerived q).obj M)) :
    ∃ x, f x = y ∧ q ≤ fibreDim u c M x ∧
      stalkDim H r (((direct u.σ).rightDerived q).obj M) y + q ≤ stalkDim T c M x := by
  obtain ⟨x,hx,k,v⟩ := local_support u a b h m s hy
  have z := grauert_separated_on_support u a b h s m q
  refine ⟨x,k,hx.2.trans (fibreDim_eq c u a b m x).symm.le,?_⟩
  rw [stalkDim_eq H r b z,stalkDim_eq T c a m]
  exact v

theorem higher_sup (q : ℕ) (y : Y) :
    stalkDim H r (((direct u.σ).rightDerived q).obj M) y + q ≤
      ⨆ x : {z | f z = y ∧ q ≤ fibreDim u c M z}, stalkDim T c M x.val := by
  by_cases t : y ∈ moduleSupport (((direct u.σ).rightDerived q).obj M)
  · obtain ⟨x,hx,d,v⟩ := higher_stalk u a b c r h s m t
    exact v.trans (le_iSup (fun z : {z | f z = y ∧ q ≤ fibreDim u c M z} =>
      stalkDim T c M z.val) ⟨x,hx,d⟩)
  rw [stalkDim_off H r t,WithBot.bot_add]
  exact bot_le

theorem higher_le (q : ℕ) (y : Y)
    (v : ∀ x, f x = y → q ≤ fibreDim u c M x → stalkDim T c M x ≤ ((n+q : ℕ) : WithBot ℕ∞)) :
    stalkDim H r (((direct u.σ).rightDerived q).obj M) y ≤ n := by
  by_cases t : y ∈ moduleSupport (((direct u.σ).rightDerived q).obj M)
  · obtain ⟨x,hx,d,w⟩ := higher_stalk u a b c r h s m t
    have z := grauert_separated_on_support u a b h s m q
    obtain ⟨k,e⟩ := localDim_finite b t
    have l := w.trans (v x hx d)
    rw [stalkDim_eq H r b z,e,← Nat.cast_add,Nat.cast_le] at l
    rw [stalkDim_eq H r b z,e,Nat.cast_le]
    omega
  rw [stalkDim_off H r t]
  exact bot_le
end Oka.Grauert.LocalDimension
