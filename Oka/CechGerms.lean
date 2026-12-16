module

public import Oka.StalkCycles
public import Oka.StalkFiniteness

/-! The Čech complex at a base point, as a complex of modules over constants. Functoriality on coefficients and compatibility with functions on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}


abbrev complex (M : SheafOfModules.{0} A.R) := tower g.ringMap M C.large C.s.toList
abbrev Term (M : SheafOfModules.{0} A.R) (n : ℕ) := (complex g C M).X n
abbrev Tm (M : SheafOfModules.{0} A.R) (n : ℕ) := G (Term g C M n) p
abbrev diff (M : SheafOfModules.{0} A.R) (n : ℕ) := morph p ((complex g C M).d n)
abbrev Cy (M : SheafOfModules.{0} A.R) (n : ℕ) := CZ ((complex g C M).d n) p

def arrow (a : M ⟶ N) (n : ℕ) : Term g C M n ⟶ Term g C N n where
  val := {
    app := fun V => ModuleCat.ofHom
      (X := object g.ringMap M C.large C.s.toList n V.unop)
      (Y := object g.ringMap N C.large C.s.toList n V.unop)
      { toFun := act a
        map_add' := fun x y => funext fun t => map_add (action a _) (x t) (y t)
        map_smul' := fun b x => act_mul a (pull g.ringMap V.unop b) x }
    naturality := by
      intro V W i
      ext x
      exact act_res a le_rfl (pre_le f i.unop.le) x }

abbrev send (a : M ⟶ N) (n : ℕ) := morph p (arrow g C a n)

theorem send_comp (a : M ⟶ N) (b : N ⟶ L) (x : Tm g C M n) :
    send g C b n (send g C a n x) = send g C (a ≫ b) n x := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x C.mem
  rw [send,send,send,morph_germ,morph_germ,morph_germ]
  rfl

theorem send_zero {a : M ⟶ N} {b : N ⟶ L} (e : a ≫ b = 0) (x : Tm g C M n) :
    send g C b n (send g C a n x) = 0 := by
  rw [send_comp,e]
  obtain ⟨U,_,hu,s,rfl⟩ := repr x C.mem
  rw [send,morph_germ]
  exact (congrArg (germ _ hu) (show action (arrow g C (0 : M ⟶ L) n) U s = 0 from
    funext fun _ => rfl)).trans (at_zero hu)

theorem diff_zero (x : Tm g C M 0) : diff g C M 0 x = 0 := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x C.mem
  rw [diff,morph_germ,(complex g C M).start]
  exact at_zero hu

theorem square (x : Tm g C M n) : diff g C M (n+1) (diff g C M n x) = 0 :=
  zero_morph ((complex g C M).sq _) x

theorem commute (a : M ⟶ N) (x : Tm g C M n) :
    diff g C N n (send g C a n x) = send g C a (n+1) (diff g C M n x) := by
  cases n with
  | zero => rw [diff_zero,diff_zero,map_zero]
  | succ n =>
    obtain ⟨U,_,hu,s,rfl⟩ := repr x C.mem
    simp only [diff,send,morph_germ]
    exact congrArg (germ (Term g C N (n+2)) hu)
      (δ_act (l := C.s.toList) (Ω := C.large) (U := pre f U) (n := n+1) a s)

def cycleMap (a : M ⟶ N) (n : ℕ) : Cy g C M n →ₗ[K B] Cy g C N n :=
  (send g C a n).restrict (fun x hx => by
    rw [LinearMap.mem_ker,commute,show diff g C M n x = 0 from hx,map_zero])

abbrev scalar (g : Map A B f) (z : B.Global) : A.Global := pull g.ringMap ⊤ z

theorem scalar_send (z : B.Global) (n : ℕ) :
    send g C (Cuts.multiply M (scalar g z)) n =
      morph p (Cuts.multiply (Term g C M n) z) := by
  have h : arrow g C (Cuts.multiply M (scalar g z)) n =
      Cuts.multiply (Term g C M n) z := by
    ext V s
    funext t
    change Co M C.large (pre f V.unop) C.s.toList n at s
    let D := area C.large (pre f V.unop) t
    change ρ A.R (le_top (a := D)) (scalar g z) • s t =
      ρ A.R (area_le (Ω := C.large) (U := pre f V.unop) t)
        (pull g.ringMap V.unop (ρ B.R le_top z)) • s t
    rw [← pull_res,Transfer.rr]
    rfl
  rw [send,h]

end Oka.Grauert.AtPoint
