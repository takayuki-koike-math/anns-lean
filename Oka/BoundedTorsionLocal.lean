module

public import Oka.BoundedTorsionRows
public import Oka.CoefficientCuts

/-! The torsion of a finite type analytic module at a point has bounded exponent, with no hypothesis on the zero locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PowerBound
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R} {M : SheafOfModules.{0} S}
variable {D : Thickening S B} {z : Coeff S ⊤} {n : ℕ}


theorem stein (b : IsStein B) (p : Y) (t : B.Global) (h : N.IsFiniteType) :
    ∃ n, Holds p N t n := by
  obtain ⟨J,fJ,c,A,hA,hc⟩ := b.coordinates p
  obtain ⟨U,hp,I,fI,s,hs⟩ := generating h p
  obtain ⟨V,i,hv,L,fL,G,hG,hg⟩ :=
    finite_rows b.calculus (hc.repr _ hA) (torsion s t)
      (fun {_} i a ha {_} j => torsion_cut s t i a ha j) hp
  obtain ⟨n,hn⟩ := bound_mix s t i G hG
  refine ⟨n,?_⟩
  intro W hw x m hm
  let k : W ⊓ V ≤ V := inf_le_right
  let l : W ⊓ V ≤ W := inf_le_left
  obtain ⟨P,j,hp',a,ha⟩ := hs.expand (k.trans i) (rst N l x) p ⟨hw,hv⟩
  have he : combine s ((j.trans k).trans i) a = rst N (j.trans l) x :=
    ha.trans (rst_rst _ _ _ _)
  have ht : torsion s t P ((j.trans k).trans i) a :=
    ⟨m,by rw [he,← restrict,hm,rst_zero]⟩
  obtain ⟨Z,r,hz,d,hd⟩ := hg P (j.trans k) hp' a ht
  refine ⟨Z,r.trans (j.trans l),hz,?_⟩
  have h₀ := hn Z (r.trans (j.trans k)) d
  rw [hd,combine_cut s ((j.trans k).trans i) r,he,rst_rst] at h₀
  exact h₀

theorem of_open (hp : p ∈ U)
    (h : Holds ⟨p,hp⟩ (Open.restrict U M)
      (ρ S (le_top (a := Open.up U ⊤)) z) n) : Holds p M z n := by
  intro V hv x m hm
  let a : Sec (Open.restrict U M) (Open.down U V) :=
    (Open.sec U M _).symm (rst M (Open.cut U V) x)
  have e (W : Opens U) (y : Sec (Open.restrict U M) W) (k : ℕ) :
      Open.sec U M W (powAct (M := Open.restrict U M)
        (ρ S (le_top (a := Open.up U ⊤)) z) k y) =
      powAct (M := M) z k (Open.sec U M W y) := by
    change ρ S (Open.up_mono U (le_top (a := W))) ((ρ S le_top z)^k) •
      Open.sec U M W y = _
    rw [← map_pow,Transfer.rr]
  have he : powAct (M := Open.restrict U M) (ρ S (le_top (a := Open.up U ⊤)) z) m a = 0 := by
    apply (Open.sec U M _).injective
    rw [e,map_zero]
    exact (restrict (Open.cut U V) x).symm.trans (by rw [hm,rst_zero])
  obtain ⟨Z,k,hz,ht⟩ := h (show (⟨p,hp⟩ : U) ∈ Open.down U V from hv) a m he
  refine ⟨Open.up U Z,(Open.up_mono U k).trans (Open.cut U V),(Open.up_mem _ _).mpr hz,?_⟩
  have hr := congrArg (Open.sec U M Z) ht
  rw [e,map_zero] at hr
  rw [← rst_rst M (Open.up_mono U k) (Open.cut U V)]
  exact hr

theorem reduced (b : Atlas B) (p : Y) (t : B.Global) (h : N.IsFiniteType) :
    ∃ n, Holds p N t n := by
  obtain ⟨U,_,hp,hb⟩ := b p ⊤ trivial
  obtain ⟨n,hn⟩ := stein hb ⟨p,hp⟩ (ρ B.R (le_top (a := Open.up U ⊤)) t) (Open.finite U h)
  exact ⟨n,of_open hp hn⟩

end Oka.Grauert.PowerBound
