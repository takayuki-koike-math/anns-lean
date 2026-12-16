module

public import Oka.CechSheaf

/-! The restriction of an ordered Čech complex to a shrunken Leray cover
is a quasi-isomorphism on sections, in every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
open Resolution
variable {q : ℕ} {J : InjectiveResolution M}



abbrev cell (x : Sec (sheaf σ M Ω l n) D) : Co M Ω (pre f D) l n := x

theorem is_bdry (J : InjectiveResolution M) (x : Sec (sheaf σ M Ω l (q+1)) D) :
    Coboundary (q := q) J 0 (cell σ x) ↔
      ∃ y, action ((tower σ M Ω l).d q) D y = x := by
  cases q with
  | zero =>
    constructor
    · rintro ⟨y,hy,hb⟩
      have e : y = 0 := at_zero _ _ hb
      rw [e,δ_zero] at hy
      exact ⟨0,(map_zero _).trans hy⟩
    · rintro ⟨y,rfl⟩
      exact zero_coboundary _ _ _
  | succ q =>
    constructor
    · rintro ⟨y,hy,_⟩
      exact ⟨y,hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨cell σ y,hy,by trivial⟩

theorem link_forward (J : InjectiveResolution M) (h : pre f D ≤ l.toFinset.sup Ω)
    (x : Sec (sheaf σ M Ω l (q+1)) D)
    (hx : action ((tower σ M Ω l).d (q+1)) D x = 0) :
    ∃ z : Sec (syz J q) (pre f D), Link J Ω (pre f D) l (n := 0) (q := q) (cell σ x) z :=
  Link.forward h (Nat.zero_add q) hx

theorem link_backward (J : InjectiveResolution M) (h : Leray M Ω (pre f D) l)
    (z : Sec (syz J q) (pre f D)) :
    ∃ x : Sec (sheaf σ M Ω l (q+1)) D, action ((tower σ M Ω l).d (q+1)) D x = 0 ∧
      Link J Ω (pre f D) l (n := 0) (q := q) (cell σ x) z :=
  Link.backward h (n := 0) (Nat.zero_add q) z

theorem link_res (k : Λ ≤ Ω) {z : Sec (syz J q) (pre f D)}
    {x : Sec (sheaf σ M Ω l (q+1)) D}
    (e : Link J Ω (pre f D) l (n := 0) (q := q) (cell σ x) z) :
    Link J Λ (pre f D) l (n := 0) (q := q)
      (cell σ (M := M) (Ω := Λ) (l := l) (n := q+1) (D := D)
        (action ((shrinkCover σ k M l).r (q+1)) D x)) z := by
  have h := e.restrict k le_rfl
  rw [rst_id] at h
  exact h

theorem comparison (k : Λ ≤ Ω) (basis : Tests P) (cover : pre f P ≤ l.toFinset.sup Λ)
    (ha : ∀ {W : Opens Y}, W ≤ P → basis.good W → Leray M Ω (pre f W) l ∧ Leray M Λ (pre f W) l) :
    Comparison (shrinkCover σ k M l) basis := by
  let J := injectiveResolution M
  intro n D i hD
  have hc := (pre_le f i).trans cover
  cases n with
  | zero =>
    constructor
    · intro x hx
      exact ⟨x,0,map_zero _,by rw [map_zero,add_zero]; rfl⟩
    · intro x _ _ _
      exact ⟨x,rfl⟩
  | succ q =>
    let T := tower σ M Ω l
    let T' := tower σ M Λ l
    let r := shrinkCover σ k M l
    constructor
    · intro x hx
      obtain ⟨z,hz⟩ := link_forward σ J hc x hx
      obtain ⟨y,hy,he⟩ := link_backward σ J (ha i hD).1 z
      have hb := hz.sub (link_res σ k he)
      have hl : Coboundary J 0
          (cell σ (M := M) (Ω := Λ) (l := l) (D := D) (n := q+1)
            (x - action (r.r (q+1)) D y)) := hb.coboundary (ha i hD).2 (by
              rw [sub_self]; exact zero_boundary _ _)
      obtain ⟨w,hw⟩ := (is_bdry σ J _).mp hl
      exact ⟨w,y,hy,(sub_eq_iff_eq_add.mp hw.symm)⟩
    · intro x hx y hy
      have he : pre f D ≤ l.toFinset.sup Ω :=
        hc.trans (Finset.sup_le fun j hj => (k j).trans (Finset.le_sup hj))
      obtain ⟨z,hz⟩ := link_forward σ J he x hx
      have hb := (link_res σ k hz).boundary hc ((is_bdry σ J _).mpr ⟨y,hy⟩)
      exact (is_bdry σ J _).mp (hz.coboundary (ha i hD).1 hb)

end Oka.Grauert.Cech
