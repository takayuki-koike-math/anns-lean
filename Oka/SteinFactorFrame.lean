module

public import Oka.SteinFactorSeparation

/-! After restriction to the base neighbourhood the generators are global functions, and give local expressions for all germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}


open Stein.Open Locality

def makeGlobal (C : Functions W) (s : Coeff C.R P) : (onOpen C P).Global :=
  ρ C.R (up_le P) s

theorem global_val (s : Coeff C.R P) (x : P) :
    (onOpen C P).val (makeGlobal C s) x = C.ev x s :=
  C.res (up_le P) ⟨x.val,up_top P x.property⟩ s

structure Frame (C : Functions W) (B : Functions Y) (k : TopCat.of W ⟶ TopCat.of Y)
    (s : I → C.Global) : Prop where
  sep : ∀ x y : W, k x = k y → C.tuple s x = C.tuple s y → x = y
  localRep : ∀ (P : Opens W) (t : Coeff C.R P) (x : P),
    ∃ (V : Opens Y) (_ : k x ∈ V) (a : I → Coeff B.R V), ∀ᶠ y in 𝓝 x.val,
      ∀ (hy : y ∈ P) (hv : k y ∈ V),
        C.ev ⟨y,hy⟩ t = ∑ i, B.ev ⟨k y,hv⟩ (a i) * C.val (s i) y

theorem Generates.rep [T1Space W] [NormalSpace W] {s : I → Coeff C.R (pre k V)}
    (hs : Generates C B k V s) (h : FiniteOver k)
    (t : Coeff C.R P) (x : pre k V) (hx : x.val ∈ P) :
    ∃ (D : Opens Y) (_ : D ≤ V) (_ : k x ∈ D) (a : I → Coeff B.R D), ∀ᶠ y in 𝓝 x.val,
      ∀ (hy : y ∈ P) (hv : k y ∈ V) (hd : k y ∈ D),
        C.ev ⟨y,hy⟩ t = ∑ i, B.ev ⟨k y,hd⟩ (a i) * C.ev ⟨y,hv⟩ (s i) := by
  obtain ⟨L,i,hl,Q,hq,_,u,hu⟩ := local_extension (j := 𝟙 (TopCat.of W))
    h (show k x ∈ V from x.property) hx t
  obtain ⟨D,j,hd,a,ha⟩ := hs L i u _ hl
  refine ⟨D,j.trans i,hd,a,?_⟩
  filter_upwards [Q.isOpen.mem_nhds hq] with y hy hp hv he
  exact (hu ⟨y,j he⟩ hy hp).symm.trans (ha ⟨y,he⟩)

theorem Generates.frame [T1Space W] [NormalSpace W] {s : I → Coeff C.R (pre k V)}
    (hs : Generates C B k V s) (h : FiniteOver k) :
    Frame (onOpen C (pre k V)) (onOpen B V) (part k V) (fun i => makeGlobal C (s i)) where
  sep x y e d := hs.separates h x y (congrArg (fun w : V => w.val) e) fun i =>
    (global_val (s i) x).symm.trans ((congrFun d i).trans (global_val (s i) y))
  localRep := by
    intro P t x
    obtain ⟨D,i,hd,a,ha⟩ := hs.rep h t x.val ((up_mem _ x.val).mpr x.property)
    refine ⟨down V D,hd,fun r => ρ B.R (Open.cut V D) (a r),?_⟩
    filter_upwards [(continuous_subtypeVal.tendsto x.val).eventually ha] with y hy hp hv
    refine (hy ((up_mem _ y).mpr hp) y.property hv).trans (Finset.sum_congr rfl fun r _ => ?_)
    exact congrArg₂ (· * ·)
      (B.res (Open.cut V D) ⟨k y.val,(up_mem V (part k V y)).mpr hv⟩ (a r)).symm
      (global_val (s r) y).symm
end Oka.Grauert.SteinFactor
