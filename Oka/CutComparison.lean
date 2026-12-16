module

public import Oka.CutCompact

/-! The cohomology comparison lifts a single null sequence of restricted cycles, with no choice depending on smaller test opens. -/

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
variable [Fintype J]


theorem restrict_cont (H : Scalars sm) (F : Fields sm C)
    (P : Columns (C.X (n+1)) U J) (i : V ≤ U) (k : W ≤ V) :
    (Zone H F P i).S.cont (Zone H F P (k.trans i)).S (zcutHom P i k) := by
  let _ := (F.atOpen n V).S.metric
  let _ := (F.atOpen n W).S.metric
  let _ := (H.R V).S.metric
  let _ := (H.R W).S.metric
  have a : Continuous (rest (C.X n) k) := F.res n k
  have b : Continuous (ρ A.R k) := H.res k
  have c : Continuous (fun z : Z (C.d n) P i => cut k z.val.2) :=
    continuous_pi fun j => b.comp ((continuous_apply j).comp
      (continuous_snd.comp continuous_subtypeVal))
  exact ((a.comp (continuous_fst.comp continuous_subtypeVal)).prodMk c).subtype_mk
    (fun z => (zcut k z).property)

theorem move_cont (H : Scalars sm) (e : Relative F G r)
    (P : Columns (C.X (n+1)) U J) (i : V ≤ U) :
    (Zone H F P i).S.cont (Zone H G (target r P) i).S (move r P i) := by
  let _ := (F.atOpen n V).S.metric
  let _ := (G.atOpen n V).S.metric
  let _ := (H.R V).S.metric
  have a : Continuous (action (r.r n) V) := e n V
  have c : Continuous (fun z : Z (C.d n) P i => z.val.2) :=
    continuous_snd.comp continuous_subtypeVal
  exact ((a.comp (continuous_fst.comp continuous_subtypeVal)).prodMk c).subtype_mk
    (fun z => (move r P i z).property)

theorem via_cont (H : Scalars sm) (e : Relative F G r) (P : Columns (C.X (n+1)) U J)
    (i : V ≤ U) (k : W ≤ V) :
    (Zone H F P i).S.cont (Zone H G (target r P) (k.trans i)).S (via r P i k) := by
  let _ := (Zone H F P i).S.metric
  let _ := (Zone H F P (k.trans i)).S.metric
  let _ := (Zone H G (target r P) (k.trans i)).S.metric
  exact (show Continuous _ from move_cont H e P (k.trans i)).comp
    (show Continuous _ from restrict_cont H F P i k)

abbrev back (C : Tower A.R) {n : ℕ}
    (P : Columns (C.X (n+1)) U J) (i : V ≤ U) :=
  bdry (C.sq' n) P i

theorem back_cont (H : Scalars sm) (F : Fields sm C)
    (P : Columns (C.X (n+1)) U J) (i : V ≤ U) :
    (F.atOpen (n-1) V).S.cont (Zone H F P i).S (back C P i) := by
  let _ := (F.atOpen (n-1) V).S.metric
  let _ := (F.atOpen n V).S.metric
  let _ := (H.R V).S.metric
  have hc : (F.atOpen (n-1) V).S.cont (F.atOpen n V).S (action (C.before n) V) := by
    cases n with
    | zero =>
      let _ := (F.atOpen 0 V).S.metric
      exact continuous_id (X := Sec (C.X 0) V)
    | succ n => exact F.diff n V
  have a : Continuous (action (C.before n) V) := hc
  exact (a.prodMk (continuous_const (y := (0 : Row A.R P.I V)))).subtype_mk
    (fun z => (back C P i z).property)

theorem lift_compare (H : Scalars sm) (e : Relative F G r) (c : Comparison r basis)
    (h : Tail r basis m n P) (hv : basis.good V)
    {z : ℕ → Z (D.d n) (target r P) i} (hz : (Zone H G (target r P) i).S.zero z) :
    ∃ y x, (G.atOpen (n-1) V).S.zero y ∧ (Zone H F P i).S.zero x ∧
      ∀ j, back D (target r P) i (y j) + move r P i (x j) = z j := by
  let A := G.atOpen (n-1) V
  let B := Zone H F P i
  let M := Zone H G (target r P) i
  let _ := A.S.metric
  let _ := A.S.complete
  let _ := A.S.separable
  let _ := A.S.iso
  let _ := B.S.metric
  let _ := B.S.complete
  let _ := B.S.separable
  let _ := B.S.iso
  let _ := M.S.metric
  let _ := M.S.complete
  let _ := M.S.iso
  let _ := M.S.add
  let L : Sec (D.X (n-1)) V × Z (C.d n) P i →+ Z (D.d n) (target r P) i :=
    (back D (target r P) i).toAddMonoidHom.comp (AddMonoidHom.fst _ _) +
    (move r P i).toAddMonoidHom.comp (AddMonoidHom.snd _ _)
  have hl : Function.Surjective L := by
    intro w
    obtain ⟨a,b,hw⟩ := cone_hit (r.comm n) h.compatible
      (c n (i.trans h.le) hv).1 (c (n+1) (i.trans h.le) hv).2 (D.sq' n) w
    exact ⟨(a,b),hw.symm⟩
  have hc : Continuous L :=
    ((show Continuous _ from back_cont H G (target r P) i).comp continuous_fst).add
      ((show Continuous _ from move_cont H e P i).comp continuous_snd)
  obtain ⟨v,hv,eq⟩ := Series.lift_null L hl hc (y := z) hz
  exact ⟨fun j => (v j).1,fun j => (v j).2,(continuous_fst.tendsto _).comp hv,
    (continuous_snd.tendsto _).comp hv,eq⟩

end Oka.Grauert.Cut
