module

public import Oka.CutComparison

/-! Iterating coordinate cuts. The final test open stays fixed during induction, so each compact subset may use its own bound. -/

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


inductive Path (good : Opens Y → Prop) (H : Scalars sm) (F : Fields sm C) (B : Opens Y) :
    ∀ {V : Opens Y}, V ≤ B → Prop
  | refl : Path good H F B (le_refl B)
  | step {V W : Opens Y} {i : V ≤ B} {k : W ≤ V} {s : Coeff A.R V}
      (prev : Path good H F B i) (hv : good V) (e : Edge H F s k) :
      Path good H F B (k.trans i)

theorem via_more (r : Restriction C D) (x : Z (C.d n) P i) (k : W ≤ V) (l : T ≤ W) :
    via r P (k.trans i) l (zcut k x) = via r P i (l.trans k) x := by
  change move _ _ _ (zcut _ (zcut k x)) = move r P _ (zcut (l.trans k) x)
  rw [zcut_twice]

theorem via_out (r : Restriction C D) (x : Z (C.d n) P i) (k : W ≤ V) (l : T ≤ W) :
    zcut l (via r P i k x) = via r P i (l.trans k) x := by
  change zcut l (shrink (r.comm n) _ _ (zcut k x)) = shrink (r.comm n) _ _ (zcut (l.trans k) x)
  rw [zcut_shrink,zcut_twice]

theorem via_refl (r : Restriction C D) (x : Z (C.d n) P i) :
    via r P i le_rfl x = move r P i x := by
  change move _ _ _ (zcut _ x) = _
  have e : zcut (le_refl V) x = x := Subtype.ext (Prod.ext (rst_id _ _) (cut_id _))
  rw [e]

variable [Fintype J]

theorem via_power (H : Scalars sm) (F : Fields sm C) (r : Restriction C D) (k : W ≤ V)
    (l : T ≤ W) (d : Grid → ℝ) (hd : ∀ p, 0 < d p) (p : Grid) (s : Coeff A.R V)
    (x : Z (C.d n) P i) :
    let _ := (Zone H F P i).S.real
    weights sm (ρ A.R (l.trans k) s) d p •
      via r P i (l.trans k) ((d p ^ p.2) • x) =
    via r P (k.trans i) l ((zAxis (C.d n) P i s k).term p.2 x) := by
  let _ := (Zone H F P i).S.real
  change weights _ _ _ _ • _ =
    via _ _ _ _ ((ρ A.R k s ^ p.2) • zcut k x)
  rw [(Zone H F P i).real,via_smul,via_smul,via_more,map_pow,Transfer.rr,Compact.res_scalar]
  let c := scalarHom sm T
  let b := d p ^ p.2
  have h : 0 < b := pow_pos (hd p) _
  change (c b⁻¹ * _ : Coeff A.R T) • (c b • _) = _
  have comm (x y z : Coeff A.R T) : x * y * z = x * z * y := by
    apply A.ext
    intro t
    simp only [map_mul,mul_right_comm]
  rw [← mul_smul,comm,← map_mul,inv_mul_cancel₀ h.ne',map_one,one_mul]

theorem Path.reach (e : Relative F G r)
    (top : ∀ V, ∀ x : Sec (C.X (m+1)) V, x = 0) (tail : Tail r basis m n P)
    {b : B ≤ U} {j : V ≤ B} {l : L ≤ V}
    {z : ℕ → Z (D.d n) (target r P) (j.trans b)}
    (a : Atoms (Zone H F P b).S (Zone H G (target r P) (j.trans b)).S (via r P b j) z)
    (v : let _ := (Zone H G (target r P) (l.trans (j.trans b))).S.metric
      Bounded (Zone H G (target r P) (l.trans (j.trans b))).probes
        (Gauge.mult (fun n => zcut l (z n))) (normGauge sm L))
    {t : W ≤ B} (h : Path basis.good H F B t) (k : L ≤ W) :
    let _ := (Zone H G (target r P) (l.trans (j.trans b))).S.metric
    let _ := (Zone H G (target r P) (l.trans (j.trans b))).S.add
    Reach (Zone H F P (t.trans b)).S v (via r P (t.trans b) k) := by
  let ZL := Zone H G (target r P) (l.trans (j.trans b))
  let _ := ZL.S.metric
  let _ := ZL.S.add
  let _ := ZL.act
  induction h with
  | refl =>
    let ZV := Zone H G (target r P) (j.trans b)
    let _ := ZV.S.real
    let _ := ZV.S.metric
    have hs (s : ℝ) (x : Z (D.d n) (target r P) (j.trans b)) :
        zcut l (s • x) = scalarHom sm L s • zcut l x := by
      rw [ZV.real,zcut_smul,Compact.res_scalar]
      rfl
    have hw := a.reach (via_linear H F G r P b j) (scalarHom sm L) (scalar_le sm L)
      (zcutHom _ _ l) (restrict_cont H G _ _ _) hs v
    intro _ _ x hx
    obtain ⟨w,hw',he⟩ := hw x hx
    exact ⟨w,hw',fun n => (he n).trans (via_out r _ _ _)⟩
  | @step V₀ W₀ i₀ k₀ s₀ _ hv edge ih =>
    apply (ih (k.trans k₀)).step (edge.cycles hv top tail (i₀.trans b))
      (via_cont H e P _ k)
    intro d hd hl
    exact ⟨_,(edge.unit.res k).geometric sm hd hl,fun p x => by
      rw [Transfer.rr]
      exact via_power H F r k₀ k d hd p s₀ x⟩

end Oka.Grauert.Cut
