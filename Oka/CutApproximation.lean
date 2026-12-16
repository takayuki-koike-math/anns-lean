module

public import Oka.CutResolution

/-! A common finite head on every smaller test open. Compactness is required only of the component maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {C D : Tower A.R} {r : Restriction C D}
variable {O : Opens Y} {basis : Tests O} {m n : ℕ}
variable {P : Columns (C.X (n+1)) U J} {i : V ≤ U} {k : W ≤ V}
variable {H : Scalars sm} {F : Fields sm C} {G : Fields sm D}
variable {B L : Opens Y} {s : Coeff A.R V}
variable [Fintype J] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {b : B ≤ U} {j : V ≤ B}
variable {z : ℕ → Z (D.d n) (target r P) (j.trans b)}
variable {K : Compacts V}


theorem approximate (e : Relative F G r)
    (top : ∀ V, ∀ x : Sec (C.X (m+1)) V, x = 0) (tail : Tail r basis m n P)
    (hz : (Zone H G (target r P) (j.trans b)).S.zero z)
    (a : Atoms (Zone H F P b).S (Zone H G (target r P) (j.trans b)).S (via r P b j) z)
    (path : Path basis.good H F B (k.trans j))
    (hk : Inside k K)
    {y : ℕ → Sec (D.X (n-1)) V} (hy : (G.atOpen (n-1) V).S.zero y)
    (u : ℕ → Z (D.d n) (target r P) (j.trans b))
    (eq : ∀ l, back D (target r P) (j.trans b) (y l) + u l = z l)
    {w : ℕ → (normGauge sm V).Space}
    (ev : let _ := (Zone H G (target r P) (j.trans b)).S.metric
      let _ := (Zone H G (target r P) (j.trans b)).S.add
      ∀ l, (Profile.bound hz).sum (w l) = u l)
    (N : ℕ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ l, ‖(w l).val K‖ ≤ c)
    (hs : ∀ l ≥ N, ‖(w l).val K‖ ≤ 1/2) :
    ∃ L : Perturbation (Coeff A.R W)
      (back D (target r P) (k.trans (j.trans b))).toAddMonoidHom (fun l : Fin N => zcut k (u l)),
      ∀ x, ∃ w, L.π w = move r P (k.trans (j.trans b)) x := by
  let X := Zone H G (target r P) (j.trans b)
  let ZW := Zone H G (target r P) (k.trans (j.trans b))
  let YW := G.atOpen (n-1) W
  let _ := X.S.metric
  let _ := X.S.add
  let _ := ZW.S.metric
  let _ := ZW.S.add
  let _ := ZW.act
  let _ := YW.S.metric
  let _ := YW.S.add
  have z' : ZW.S.zero (fun l => zcut k (z l)) :=
    hz.map (g := zcutHom _ _ _) (restrict_cont H G _ _ _)
  have y' : YW.S.zero (fun l => rst _ k (y l)) :=
    hy.map (g := rest _ k) (G.res _ k)
  refine matrix_approximation (b := back D (target r P) (k.trans (j.trans b)))
    (r := (move r P (k.trans (j.trans b))).toAddMonoidHom)
    (x := fun l => zcut k (u l)) (m := fun l => toSmall k hk (w l))
    (back_cont H G _ _) (Profile.bound z') (Profile.bound y') ?_ ?_
    hc (fun l K' => (toSmall_le _ hk _ K').trans (h l)) N
    (fun l hl K' => (toSmall_le _ hk _ K').trans (hs l hl))
    (cover e top tail a path (Profile.bound z'))
  · intro l
    have he := congrArg (zcut k) (eq l)
    unfold back at he
    rw [zcut_add,zcut_bdry] at he
    exact he
  · intro l
    exact (eval_toSmall (H := H) (G := G) (P := target r P) hk (Profile.bound hz)
      (Profile.bound z') (w l)).trans (congrArg (zcut k) (ev l))

theorem uniform_approx (e : Relative F G r) (cmp : Comparison r basis)
    (top : ∀ V, ∀ x : Sec (C.X (m+1)) V, x = 0) (tail : Tail r basis m n P)
    (b : B ≤ U) (compact : Joint H F G r j) (hv : basis.good V)
    (path : Path basis.good H F B j)
    {l : T ≤ V} (hl : Inside l K)
    (paths : ∀ {W : Opens Y} (k : W ≤ T), basis.good W →
      Path basis.good H F B ((k.trans l).trans j)) :
    Approx basis.good (r.comm n) (D.sq' n) P (l.trans (j.trans b)) := by
  obtain ⟨z,hz,a⟩ := (compact.cycles P b).atoms
  obtain ⟨y,x,hy,hx,eq⟩ := lift_compare H e cmp tail hv hz
  obtain ⟨w,hw,ev⟩ := resolve e top tail hz a path x hx
  obtain ⟨N,c,hc,hu,hs⟩ := hw.cutoff K
  let u := fun l => move r P (j.trans b) (x l)
  refine ⟨Fin N,inferInstance,fun t => zcut l (u t),?_⟩
  intro W k hW
  have he : (fun t : Fin N => zcut k (zcut l (u t))) =
      fun t : Fin N => zcut (k.trans l) (u t) := funext fun t => zcut_twice _ _ _
  rw [he]
  exact approximate e top tail hz a (paths k hW) (fun x => hl ⟨x.val,k x.property⟩)
    hy u eq ev N c hc hu hs

end Oka.Grauert.Cut
