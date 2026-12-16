module

public import Oka.CutTower

/-! Compactness of simultaneous restriction in the base and the covering sets passes to closed cycles. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
variable {E F G E' F' G' : Type}
variable [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
variable [AddCommGroup E'] [AddCommGroup F'] [AddCommGroup G']
variable {D : Space E} {D' : Space E'} {T : Space F} {T' : Space F'}
variable {U : Space G} {U' : Space G'}


theorem CompactMap.prod {f : E → E'} {g : F → F'} (h : CompactMap D D' f)
    (k : CompactMap T T' g) : CompactMap (D.prod T) (D'.prod T') (Prod.map f g) := by
  let _ := D.metric
  let _ := D'.metric
  let _ := T.metric
  let _ := T'.metric
  obtain ⟨K,hK,hf⟩ := h
  obtain ⟨L,hL,hg⟩ := k
  refine ⟨K ×ˢ L,hK.prod hL,?_⟩
  have a : ∀ᶠ x : E × F in 𝓝 0, f x.1 ∈ K := (continuous_fst.tendsto (0 : E × F)) hf
  have b : ∀ᶠ x : E × F in 𝓝 0, g x.2 ∈ L := (continuous_snd.tendsto (0 : E × F)) hg
  exact a.and b

theorem CompactMap.pi {f : E → E'} (h : CompactMap D D' f) (I : Type) [Fintype I] :
    CompactMap (D.pi I) (D'.pi I) (fun x i => f (x i)) := by
  let _ := D.metric
  let _ := D'.metric
  obtain ⟨K,hK,hf⟩ := h
  refine ⟨univ.pi (fun _ : I => K),isCompact_univ_pi (fun _ => hK),?_⟩
  have e : ∀ᶠ x : I → E in 𝓝 0, ∀ i : I, f (x i) ∈ K :=
    eventually_all.mpr (fun i => (continuous_apply i).tendsto (0 : I → E) hf)
  filter_upwards [e] with x hx i _
  exact hx i
end

open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {C D : Tower A.R} {r : Restriction C D}
variable {O : Opens Y} {basis : Tests O} {m n : ℕ}
variable {P : Columns (C.X (n+1)) U J} {i : V ≤ U} {k : W ≤ V}
variable {H : Scalars sm} {F : Fields sm C} {G : Fields sm D}

abbrev target (r : Restriction C D) (P : Columns (C.X (n+1)) U J) :=
  P.image (r.r (n+1))

abbrev move (r : Restriction C D) (P : Columns (C.X (n+1)) U J) (i : V ≤ U) :=
  shrink (r.comm n) P i

def via (r : Restriction C D) (P : Columns (C.X (n+1)) U J) (i : V ≤ U) (k : W ≤ V) :
    Z (C.d n) P i →+ Z (D.d n) (target r P) (k.trans i) :=
  (move r P (k.trans i)).toAddMonoidHom.comp (zcutHom P i k)

structure Joint (H : Scalars sm) (F : Fields sm C) (G : Fields sm D)
    (r : Restriction C D) (k : W ≤ V) : Prop where
  base : CompactMap (H.R V).S (H.R W).S (ρ A.R k)
  terms : ∀ n, CompactMap (F.atOpen n V).S (G.atOpen n W).S
    (fun x => action (r.r n) W (rst (C.X n) k x))

def Relative (F : Fields sm C) (G : Fields sm D) (r : Restriction C D) : Prop :=
  ∀ n V, (F.atOpen n V).S.cont (G.atOpen n V).S (action (r.r n) V)

variable [Fintype J]

theorem closed_box (H : Scalars sm) (F : Fields sm C) (P : Columns (C.X (n+1)) U J)
    (i : V ≤ U) :
    let _ := (Box H F n P.I V).S.metric
    IsClosed (cycles (C.d n) P i : Set (Pair (A := A) (C.X n) P.I V)) := by
  let _ := (Box H F n P.I V).S.metric
  let _ := (Box H F (n+1) J V).S.metric
  have eq : (cycles (C.d n) P i : Set (Pair (A := A) (C.X n) P.I V)) =
      {x | delta (C.d n) P i x = 0} := Set.ext (fun x => (delta_zero x).symm)
  rw [eq]
  exact isClosed_eq (show Continuous _ from cont_delta H _ _ (F.diff n V) P i) continuous_const

theorem Joint.cycles (h : Joint H F G r k) (P : Columns (C.X (n+1)) U J)
    (i : V ≤ U) :
    CompactMap (Zone H F P i).S (Zone H G (target r P) (k.trans i)).S (via r P i k) := by
  let _ := (F.atOpen n V).S.metric
  let _ := (G.atOpen n W).S.metric
  let _ := (H.R V).S.metric
  let _ := (H.R W).S.metric
  obtain ⟨L,hL,hv⟩ := (h.terms n).prod (h.base.pi P.I)
  have e := Topology.IsClosedEmbedding.subtypeVal
    (p := fun x => x ∈ Grauert.cycles (D.d n) (target r P) (k.trans i))
    (closed_box H G _ _)
  refine ⟨_,e.isCompact_preimage hL,?_⟩
  exact continuous_subtypeVal.tendsto (0 : Z (C.d n) P i) hv

omit [Fintype J] in
theorem via_smul (r : Restriction C D) (k : W ≤ V) (x : Z (C.d n) P i) (a : Coeff A.R V) :
    via r P i k (a • x) = ρ A.R k a • via r P i k x := by
  change move _ _ _ (zcut k (a • x)) = _ • move _ _ _ (zcut k x)
  rw [zcut_smul,map_smul]

theorem via_linear (H : Scalars sm) (F : Fields sm C) (G : Fields sm D)
    (r : Restriction C D) (P : Columns (C.X (n+1)) U J) (i : V ≤ U) (k : W ≤ V) :
    (Zone H F P i).S.linear (Zone H G (target r P) (k.trans i)).S (via r P i k) := by
  let _ := (Zone H F P i).S.real
  let _ := (Zone H G (target r P) (k.trans i)).S.real
  intro s x
  rw [(Zone H F P i).real,(Zone H G (target r P) (k.trans i)).real,via_smul,Compact.res_scalar]

end Oka.Grauert.Cut
