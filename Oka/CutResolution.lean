module

public import Oka.CutPath

/-! Restriction of normally convergent rows. A single family of atoms represents all the images on the smaller opens. -/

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


omit [Fintype J] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem zcut_id (x : Z (C.d n) P i) : zcut (le_refl V) x = x :=
  Subtype.ext (Prod.ext (rst_id _ _) (cut_id _))

omit [Fintype J] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem Space.zero.map {E F : Type} [AddCommGroup E] [AddCommGroup F]
    {S : Space E} {T : Space F} {z : ℕ → E} (h : S.zero z)
    {g : E →+ F} (c : S.cont T g) : T.zero (fun j => g (z j)) := by
  let _ := S.metric
  let _ := T.metric
  unfold Space.zero
  simpa only [Function.comp_def,map_zero] using
    ((show Continuous g from c).tendsto _).comp (show Tendsto z atTop (𝓝 0) from h)

omit [Fintype J] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem Space.spike {E : Type} [AddCommGroup E] (S : Space E) (x : E) :
    S.zero (fun n => if n = 0 then x else 0) := by
  let _ := S.metric
  refine (tendsto_const_nhds (x := (0:E))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  exact (ite_eq_right hj.ne').symm

variable {b : B ≤ U} {j : V ≤ B}
variable {z : ℕ → Z (D.d n) (target r P) (j.trans b)}
variable (e : Relative F G r)
variable (top : ∀ V, ∀ x : Sec (C.X (m+1)) V, x = 0) (tail : Tail r basis m n P)
variable (hz : (Zone H G (target r P) (j.trans b)).S.zero z)
variable (a : Atoms (Zone H F P b).S (Zone H G (target r P) (j.trans b)).S (via r P b j) z)

include e top tail hz a in
theorem resolve (path : Path basis.good H F B j)
    (x : ℕ → Z (C.d n) P (j.trans b)) (hx : (Zone H F P (j.trans b)).S.zero x) :
    let _ := (Zone H G (target r P) (j.trans b)).S.metric
    let _ := (Zone H G (target r P) (j.trans b)).S.add
    ∃ m : ℕ → (normGauge sm V).Space, Small atTop m ∧
      ∀ i, (Profile.bound hz).sum (m i) = move r P (j.trans b) (x i) := by
  let _ := (Zone H G (target r P) (j.trans b)).S.metric
  let _ := (Zone H G (target r P) (j.trans b)).S.add
  have h := Path.reach e top tail (l := le_rfl) a
    (by simpa only [zcut_id] using Profile.bound hz) path le_rfl
  obtain ⟨w,hw,he⟩ := h x hx
  refine ⟨w,hw,?_⟩
  simpa only [zcut_id,via_refl] using he

include e top tail a in
omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem cover (path : Path basis.good H F B (k.trans j))
    (v : let _ := (Zone H G (target r P) (k.trans (j.trans b))).S.metric
      Bounded (Zone H G (target r P) (k.trans (j.trans b))).probes
        (Gauge.mult (fun n => zcut k (z n))) (normGauge sm W)) :
    let _ := (Zone H G (target r P) (k.trans (j.trans b))).S.metric
    let _ := (Zone H G (target r P) (k.trans (j.trans b))).S.add
    ∀ y, ∃ c, v.sum c = move r P (k.trans (j.trans b)) y := by
  let _ := (Zone H G (target r P) (k.trans (j.trans b))).S.metric
  let _ := (Zone H G (target r P) (k.trans (j.trans b))).S.add
  intro _ _ y
  obtain ⟨w,_,hw⟩ := Path.reach e top tail (l := k) a v path le_rfl _
    ((Zone H F P (k.trans (j.trans b))).S.spike y)
  refine ⟨w 0,?_⟩
  simpa only [via_refl,ite_true] using hw 0

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem eval_toSmall {P : Columns (D.X (n+1)) U J} {z : ℕ → Z (D.d n) P i} {K : Compacts V} (hk : Inside k K)
    (u : let _ := (Zone H G P i).S.metric
      Bounded (Zone H G P i).probes (Gauge.mult z) (normGauge sm V))
    (v : let _ := (Zone H G P (k.trans i)).S.metric
      Bounded (Zone H G P (k.trans i)).probes
        (Gauge.mult (fun n => zcut k (z n))) (normGauge sm W))
    (w : (normGauge sm V).Space) :
    let _ := (Zone H G P i).S.metric
    let _ := (Zone H G P i).S.add
    let _ := (Zone H G P (k.trans i)).S.metric
    let _ := (Zone H G P (k.trans i)).S.add
    v.sum (toSmall k hk w) = zcut k (u.sum w) := by
  let _ := (Zone H G P i).S.metric
  let _ := (Zone H G P i).S.add
  let _ := (Zone H G P (k.trans i)).S.metric
  let _ := (Zone H G P (k.trans i)).S.add
  apply HasSum.unique (v.computes _)
  convert (u.computes w).map (zcutHom P i k) (restrict_cont H G P i k) using 1
  funext n
  simp only [toSmall,Gauge.coeff_make]
  exact (zcut_smul k (z n) _).symm
  rfl

end Oka.Grauert.Cut
