module

public import Oka.ReductionSequence

/-! Descent of the module action through a locally surjective morphism of ring sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


theorem check_eq (M : SheafOfModules.{0} R) {s t : Sec M U} (a : Coeff A.R U)
    (h : ∀ (W : Opens X) (i : W ≤ U) (b : Coeff R W), D.map W b = ρ A.R i a →
      rst M i s = rst M i t) : s = t := by
  choose W i hw b hb using fun x : U => D.onto a x x.property
  exact local_eq M i (fun x hx => ⟨⟨x,hx⟩,hw _⟩) s t (fun x => h _ _ _ (hb x))

theorem check_pair (M : SheafOfModules.{0} R) {s t : Sec M U} (a b : Coeff A.R U)
    (h : ∀ (W : Opens X) (i : W ≤ U) (u v : Coeff R W), D.map W u = ρ A.R i a →
      D.map W v = ρ A.R i b → rst M i s = rst M i t) : s = t := by
  apply D.check_eq M a
  intro W i u hu
  apply D.check_eq M (ρ A.R i b)
  intro T k v hv
  rw [rst_rst,rst_rst]
  exact h _ _ (ρ R k u) v (by rw [D.map_res,hu,Transfer.rr]) (by rwa [Transfer.rr] at hv)

theorem same {u v : Coeff R U} (h : D.map U u = D.map U v) (t : Sec (D.quotient M) U) :
    u • t = v • t := by
  have he : D.map U (u-v) = 0 := by rw [map_sub,h,sub_self]
  rw [← sub_eq_zero,← sub_smul]
  exact D.quotient_ann he t

theorem exists_action (a : Coeff A.R U) (s : Sec (D.quotient M) U) :
    ∃ t : Sec (D.quotient M) U, ∀ (W : Opens X) (i : W ≤ U) (b : Coeff R W),
      D.map W b = ρ A.R i a → rst _ i t = b • rst _ i s := by
  choose W i hw b hb using fun x : U => D.onto a x x.property
  have hc : ∀ x ∈ U, ∃ y, x ∈ W y := fun x hx => ⟨⟨x,hx⟩,hw _⟩
  let u := fun x => b x • rst (D.quotient M) (i x) s
  have he (x : U) (Y : Opens X) (j : Y ≤ W x) (c : Coeff R Y)
      (h : D.map Y c = ρ A.R (j.trans (i x)) a) :
      rst (D.quotient M) j (u x) = c • rst _ (j.trans (i x)) s := by
    unfold u
    rw [rst_smul,rst_rst]
    apply D.same
    rw [D.map_res,show D.map _ (b x) = _ from hb x,Transfer.rr,h]
  obtain ⟨t,ht⟩ := rr_glue (ab (D.quotient M)) W i hc u (by
    intro x y Y j k
    change rst _ j (u x) = rst _ k (u y)
    rw [he x _ j (ρ R k (b y)) (by rw [D.map_res,show D.map _ (b y) = _ from hb y,Transfer.rr])]
    simp only [u,rst_smul,rst_rst])
  change ∀ x, rst (D.quotient M) (i x) t = u x at ht
  refine ⟨t,?_⟩
  intro V l c e
  refine local_eq (D.quotient M) (A := fun x => V ⊓ W x)
    (fun _ => inf_le_left) (fun y hy => ?_) _ _ ?_
  · obtain ⟨x,hx⟩ := hc y (l hy)
    exact ⟨x,hy,hx⟩
  · intro x
    have eq := he x _ (inf_le_right (a := V)) (ρ R inf_le_left c)
      (by rw [D.map_res,e,Transfer.rr])
    rw [← ht,rst_rst] at eq
    simpa only [rst_smul,rst_rst] using eq

def act (a : Coeff A.R U) (s : Sec (D.quotient M) U) : Sec (D.quotient M) U :=
  (D.exists_action a s).choose

theorem act_res (i : W ≤ U) {a : Coeff A.R U} {b : Coeff R W}
    (h : D.map W b = ρ A.R i a) (s : Sec (D.quotient M) U) :
    rst _ i (D.act a s) = b • rst _ i s := (D.exists_action a s).choose_spec W i b h


theorem act_map (b : Coeff R U) (s : Sec (D.quotient M) U) :
    D.act (D.map U b) s = b • s := by
  have e := D.act_res (a := D.map U b) (b := b) le_rfl (by rw [ρ_id]) s
  simpa only [rst_id] using e

theorem act_cut (i : W ≤ U) (a : Coeff A.R U) (s : Sec (D.quotient M) U) :
    rst _ i (D.act a s) = D.act (ρ A.R i a) (rst _ i s) := by
  apply D.check_eq (D.quotient M) (ρ A.R i a)
  intro T k b hb
  rw [rst_rst,D.act_res k hb,rst_rst]
  rw [Transfer.rr] at hb
  exact D.act_res _ hb s

@[instance_reducible] def scalarModule (M : SheafOfModules.{0} R) (U : Opens X) :
    Module (Coeff A.R U) (Sec (D.quotient M) U) where
  smul := D.act
  one_smul s := by
    change D.act 1 s = s
    rw [← map_one (D.map U),D.act_map,one_smul]
  mul_smul a b s := by
    change D.act (a*b) s = D.act a (D.act b s)
    apply D.check_pair _ a b
    intro W i u v hu hv
    have e : D.map W (u*v) = ρ A.R i (a*b) := by rw [map_mul,hu,hv,map_mul]
    rw [D.act_res i e,D.act_res i hu,D.act_res i hv,mul_smul]
  smul_zero a := by
    change D.act a (0 : Sec (D.quotient M) U) = 0
    apply D.check_eq _ a
    intro W i b hb
    rw [D.act_res i hb,rst_zero,smul_zero]
  smul_add a s t := by
    change D.act a (s+t) = D.act a s + D.act a t
    apply D.check_eq _ a
    intro W i b hb
    rw [D.act_res i hb,rst_add,rst_add,D.act_res i hb,D.act_res i hb,smul_add]
  add_smul a b s := by
    change D.act (a+b) s = D.act a s + D.act b s
    apply D.check_pair _ a b
    intro W i u v hu hv
    have e : D.map W (u+v) = ρ A.R i (a+b) := by rw [map_add,hu,hv,map_add]
    rw [D.act_res i e,rst_add,D.act_res i hu,D.act_res i hv,add_smul]
  zero_smul s := by
    change D.act 0 s = 0
    rw [← map_zero (D.map U),D.act_map,zero_smul]

def graded (M : SheafOfModules.{0} R) : SheafOfModules.{0} A.R where
  val := by
    letI : ∀ U, Module (A.R.obj.obj U) ((ab (D.quotient M)).obj.obj U) :=
      fun U => D.scalarModule M U.unop
    exact PresheafOfModules.ofPresheaf (R := A.R.obj) (ab (D.quotient M)).obj
      (fun _ _ f a s => D.act_cut f.unop.le a s)
  isSheaf := (D.quotient M).isSheaf

abbrev q (M : SheafOfModules.{0} R) (U : Opens X) : Sec M U →+ Sec (D.graded M) U :=
  (D.reduce M U).toAddMonoidHom

theorem q_res (i : W ≤ U) (s : Sec M U) :
    D.q M W (rst M i s) = rst (D.graded M) i (D.q M U s) := D.reduce_res i s

theorem q_smul (a : Coeff R U) (s : Sec M U) :
    D.q M U (a • s) = D.map U a • D.q M U s :=
  (map_smul (D.reduce M U) a s).trans (D.act_map a (D.reduce M U s)).symm

theorem q_lift (s : Sec (D.graded M) U) (p : X) (hp : p ∈ U) :
    ∃ (W : Opens X) (i : W ≤ U), p ∈ W ∧ ∃ t : Sec M W,
      D.q M W t = rst (D.graded M) i s := epi_lifts _ (D.row_exact M).epi_g U s p hp

end Oka.Stein.Thickening
