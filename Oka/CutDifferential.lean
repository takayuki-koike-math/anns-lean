module

public import Oka.GrauertDescent
public import Oka.CutWeights

/-! Differentials of the mapping cone on sections over an arbitrary smaller base open. -/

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
variable {M N L M' N' : SheafOfModules.{0} A.R}
variable {b : L ⟶ M} {d : M ⟶ N} {d' : M' ⟶ N'}
variable {r : M ⟶ M'} {t : N ⟶ N'}
variable {i : V ≤ U} {P : Columns N U J}


abbrev Pair (M : SheafOfModules.{0} A.R) (I : Type) (V : Opens Y) :=
  Sec M V × Row A.R I V

def delta (d : M ⟶ N) (P : Columns N U J) (i : V ≤ U) :
    Pair (A := A) M P.I V →ₗ[Coeff A.R V] Pair (A := A) N J V where
  toFun x := (action d V x.1 - lin P.s i x.2, -mix P.m i x.2)
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,map_add,lin_add]
      abel
    · funext j
      simp [mix,add_mul,Finset.sum_add_distrib,add_comm]
  map_smul' c x := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,map_smul,lin_smul,smul_sub,RingHom.id_apply]
    · funext j
      simp [mix,mul_assoc,Finset.mul_sum]

theorem delta_zero (x : Pair (A := A) M P.I V) :
    delta d P i x = 0 ↔ Closed d P i x.1 x.2 := by
  simp only [delta,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,sub_eq_zero,
    neg_eq_zero,Closed]

def rest (M : SheafOfModules.{0} A.R) (k : W ≤ V) : Sec M V →+ Sec M W where
  toFun := rst M k
  map_add' _ _ := map_add _ _ _
  map_zero' := rst_zero _ _

def trim (k : W ≤ V) (M : SheafOfModules.{0} A.R) (I : Type) :
    Pair (A := A) M I V →+ Pair (A := A) M I W where
  toFun x := (rst M k x.1,cut k x.2)
  map_zero' := Prod.ext (rst_zero _ _) (funext fun _ => map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (funext fun _ => map_add _ _ _)

theorem delta_trim (k : W ≤ V) (x : Pair (A := A) M P.I V) :
    trim (A := A) k N J (delta d P i x) =
      delta d P (k.trans i) (trim (A := A) k M P.I x) := by
  apply Prod.ext
  · change rst N k (action d V x.1 - lin P.s i x.2) = action d W _ - lin _ _ _
    have hs (a b : Sec N V) : rst N k (a-b) = rst N k a - rst N k b :=
      map_sub (rest N k) a b
    rw [hs,lin_cut,← action_res]
    rfl
  · change cut k (-mix P.m i x.2) = -mix P.m (k.trans i) (cut k x.2)
    rw [← mix_cut _ i]
    exact funext fun _ => map_neg _ _

variable {Q : Columns M V P.I} {good : Opens Y → Prop}

theorem delta_sq (sq : b ≫ d = 0) (H : Frames good b d P i Q) (k : W ≤ V)
    (x : Pair (A := A) L Q.I W) :
    delta d P (k.trans i) (delta b Q k x) = 0 := by
  apply (delta_zero _).mpr
  have e := closed_lin H.1 k x.2
  change Closed _ _ _ (action b _ x.1 - lin Q.s k x.2) (-mix Q.m k x.2)
  constructor
  · rw [map_sub,action_null sq,e.1,zero_sub]
    simp [lin,Finset.sum_neg_distrib]
  · rw [mix_neg,e.2,neg_zero]

theorem delta_onto (H : Frames good b d P i Q) (k : W ≤ V) (hw : good W)
    (y : Pair (A := A) M P.I W) (h : delta d P (k.trans i) y = 0) :
    ∃ x, delta b Q k x = y := by
  obtain ⟨c,w,he,hc⟩ := H.2 k hw _ _ ((delta_zero _).mp h)
  refine ⟨(w,-c),Prod.ext ?_ ?_⟩
  · change action b W w - lin Q.s k (-c) = y.1
    rw [he]
    simp [lin,Finset.sum_neg_distrib]
  · change -mix Q.m k (-c) = y.2
    rw [mix_neg,neg_neg,hc]

end Oka.Grauert.Cut
