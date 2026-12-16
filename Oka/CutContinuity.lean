module

public import Oka.CutDifferential

/-! The augmented differential is continuous. Thus its kernel has a complete induced topology. -/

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


structure Scalars (sm : Montel.Smooth A) where
  R : ∀ V, Profile sm V (Coeff A.R V)
  uniform : ∀ {V : Opens Y} (a : ℕ → Coeff A.R V), (R V).S.zero a → Montel.UniformNull A a
  res : ∀ {V W : Opens Y} (k : W ≤ V), (R V).S.cont (R W).S (ρ A.R k)

variable (H : Scalars sm) (B : Profile sm V (Sec M V)) (C : Profile sm V (Sec N V))

theorem smul_cont {E : Type} [AddCommGroup E] [Module (Coeff A.R V) E]
    (B : Profile sm V E) (x : E) :
    (H.R V).S.cont B.S (fun a : Coeff A.R V => a • x) := by
  let _ := B.S.metric
  let _ := B.S.add
  let _ := (H.R V).S.metric
  let _ := (H.R V).S.add
  let L : Coeff A.R V →+ E :=
    ⟨⟨fun a => a • x,zero_smul _ _⟩,fun a b => add_smul a b _⟩
  apply SeqContinuous.continuous (f := L)
  intro a b ha
  have h : Tendsto (fun n => a n - b) atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := b))
  have e : Tendsto (fun n => L (a n - b)) atTop (𝓝 0) :=
    B.action.joint _ (fun _ => x) x (H.uniform _ h) tendsto_const_nhds
  simpa only [map_sub,sub_add_cancel,zero_add,Function.comp_def] using
    e.add (tendsto_const_nhds (x := L b))

def augment (B : Profile sm V (Sec M V)) (I : Type) [Fintype I] :
    Profile sm V (Pair (A := A) M I V) := B.prod ((H.R V).pi I)

theorem cont_delta [Fintype J] (hc : B.S.cont C.S (action d V)) (P : Columns N U J)
    (i : V ≤ U) :
    (augment H B P.I).S.cont (augment H C J).S (delta d P i) := by
  let _ := B.S.metric
  let _ := C.S.metric
  let _ := C.S.add
  let _ := (H.R V).S.metric
  let _ := (H.R V).S.add
  have a : Continuous (action d V) := hc
  have e {E : Type} [AddCommGroup E] [Module (Coeff A.R V) E] (T : Profile sm V E)
      (x : E) (j : P.I) :
      let _ := T.S.metric
      Continuous (fun v : Pair (A := A) M P.I V => v.2 j • x) := by
    let _ := T.S.metric
    exact (show Continuous _ from smul_cont H T x).comp
      ((continuous_apply _).comp continuous_snd)
  refine Continuous.prodMk (a.comp continuous_fst |>.sub ?_) (Continuous.neg ?_)
  · exact continuous_finsetSum _ (fun j _ => e C (rst _ i (P.s j)) j)
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ (fun l _ => e (H.R V) (ρ A.R i (P.m l j)) l)

def zProfile [Fintype J] (hc : B.S.cont C.S (action d V)) (P : Columns N U J)
    (i : V ≤ U) : Profile sm V (Z d P i) := by
  let _ := (augment H B P.I).S.metric
  let _ := (augment H C J).S.metric
  have eq : (cycles d P i : Set (Pair (A := A) M P.I V)) =
      {x | delta d P i x = 0} := Set.ext (fun x => (delta_zero x).symm)
  exact (augment H B P.I).sub (cycles d P i) (by
    rw [eq]
    exact isClosed_eq (show Continuous _ from cont_delta H B C hc P i) continuous_const)

end Oka.Grauert.Cut
