module

public import Oka.GrauertSeries
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Absolutely summable coefficients in a complete locally multiplicatively
convex algebra. No norm on the whole algebra is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Summation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A : Type} [Ring A]



structure Gauge (A : Type) [Ring A] where
  ι : Type
  T : ι → Type
  ng : ∀ i, NormedAddCommGroup (T i)
  complete : ∀ i, CompleteSpace (T i)
  j : A →+ ∀ i, T i
  inj : Function.Injective j
  closed : IsClosed (Set.range j)
  mul : ∀ i a b, ‖j (a*b) i‖ ≤ ‖j a i‖ * ‖j b i‖

attribute [instance] Gauge.ng Gauge.complete
namespace Gauge
variable (S : Gauge A)

abbrev Entry (i : S.ι) := ↥(lp (fun _ : ℕ => S.T i) 1)
abbrev Arrays := ∀ i, S.Entry i

def rows : AddSubgroup S.Arrays where
  carrier := {x | ∀ n, (fun i => x i n) ∈ Set.range S.j}
  zero_mem' := fun _ => ⟨0,by rw [map_zero]; rfl⟩
  add_mem' := by
    intro x y hx hy n
    obtain ⟨a,ha⟩ := hx n
    obtain ⟨b,hb⟩ := hy n
    exact ⟨a+b,by rw [map_add,ha,hb]; rfl⟩
  neg_mem' := by
    intro x hx n
    obtain ⟨a,ha⟩ := hx n
    exact ⟨-a,by rw [map_neg,ha]; rfl⟩

abbrev Space := ↥S.rows

theorem continuous_at_index (i : S.ι) (n : ℕ) : Continuous (fun x : S.Entry i => x n) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact lp.norm_apply_le_norm one_ne_zero (x-y) n

theorem emb : Topology.IsClosedEmbedding S.rows.subtype := by
  apply Topology.IsClosedEmbedding.subtypeVal
  change IsClosed {x : S.Arrays | ∀ n, (fun i => x i n) ∈ Set.range S.j}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => S.closed.preimage
    (continuous_pi fun i => (S.continuous_at_index i n).comp (continuous_apply i))

def coeff (n : ℕ) : S.Space →+ A where
  toFun x := (x.property n).choose
  map_zero' := S.inj (((0:S.Space).property n).choose_spec.trans (map_zero S.j).symm)
  map_add' x y := S.inj (by
    rw [map_add,(x.property n).choose_spec,(y.property n).choose_spec]
    exact ((x+y).property n).choose_spec)

theorem get (x : S.Space) (n : ℕ) (i : S.ι) : S.j (S.coeff n x) i = x.val i n :=
  congrFun (x.property n).choose_spec i

theorem total (x : S.Space) (i : S.ι) :
    HasSum (fun n => ‖S.j (S.coeff n x) i‖) ‖x.val i‖ := by
  simpa only [get,ENNReal.toReal_one,Real.rpow_one] using
    lp.hasSum_norm (p := 1) (by simp) (x.val i)

def Normal (a : ℕ → A) : Prop := ∀ i, Summable fun n => ‖S.j (a n) i‖

def make (a : ℕ → A) (h : S.Normal a) : S.Space :=
  ⟨fun i => ⟨fun n => S.j (a n) i,(memℓp_gen_iff (p := 1) (by simp)).mpr
    (by simpa only [ENNReal.toReal_one,Real.rpow_one] using h i)⟩,fun n => ⟨a n,rfl⟩⟩

@[simp] theorem coeff_make (a : ℕ → A) (h : S.Normal a) (n : ℕ) :
    S.coeff n (S.make a h) = a n := S.inj (funext fun i => S.get _ _ i)

@[ext] theorem ext {x y : S.Space} (h : ∀ n, S.coeff n x = S.coeff n y) : x = y := by
  apply Subtype.ext
  funext i
  apply lp.ext
  funext n
  rw [← S.get,← S.get,h]

def times (a : A) (x : S.Space) : S.Space :=
  S.make (fun n => a * S.coeff n x) (fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => S.mul i _ _)
      ((S.total x i).summable.mul_left _))

@[simp] theorem coeff_times (a : A) (x : S.Space) (n : ℕ) :
    S.coeff n (S.times a x) = a * S.coeff n x := S.coeff_make _ _ _

theorem times_bound (a : A) (x : S.Space) (i : S.ι) :
    ‖(S.times a x).val i‖ ≤ ‖S.j a i‖ * ‖x.val i‖ := by
  apply hasSum_le _ (S.total _ _) ((S.total _ _).mul_left _)
  intro n
  rw [coeff_times]
  exact S.mul _ _ _

end Gauge

end Oka.Grauert.Summation
