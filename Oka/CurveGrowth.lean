module

public import Oka.CurvePowers

/-! Stalk Hilbert function of the powers of a coordinate ideal and eventual stabilisation of its constant term. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk LinearReduction


theorem growth (h : Coherent B.R N) (p : Y) (n : ℕ) :
    FiniteDimensional ℂ ↥(mult c N p ^ n).ker ∧
    FiniteDimensional ℂ (Red (mult c N p ^ n)) ∧
      powerSize c N p n = n * rank c N p + powerDefect c N p n := by
  obtain ⟨U,V,W,i,j,hw,I,J,fI,fJ,s,t,_,he⟩ := resolution c h p
  obtain ⟨hk,hf,hn⟩ := power_index c _ _ (he p hw) n
  have h1 := (index_of_resolution c _ _ (he p hw)).2
  have h2 := size_eq_rank_add_defect c h p
  have h3 : Fintype.card I = Fintype.card J + rank c N p := by omega
  rw [h3,Nat.mul_add,add_assoc] at hn
  exact ⟨hk,hf,(Nat.add_left_cancel hn).symm⟩

theorem power_ker_le {n m : ℕ} (h : n ≤ m) :
    (mult c N p ^ n).ker ≤ (mult c N p ^ m).ker := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [add_comm,pow_add,mul_apply_eq_comp,hx,map_zero]

theorem stable_ker (h : N.IsFiniteType) (p : Y) :
    ∃ k : ℕ, ∀ n ≥ k, (mult c N p ^ n).ker = (mult c N p ^ k).ker := by
  obtain ⟨k,hk⟩ := ComplexStalk.stable c.atlas.scalars (unthick B) c.atlas p (c.parameter p) h
  refine ⟨k,fun n hn => le_antisymm ?_ (power_ker_le c hn)⟩
  intro x hx
  have he := hk n x
  rw [mult_pow,mult_pow] at he
  exact he hx

theorem eventual_growth (h : Coherent B.R N) (p : Y) :
    ∃ k : ℕ, ∀ n ≥ k, powerSize c N p n = n * rank c N p + powerDefect c N p k := by
  obtain ⟨k,hk⟩ := stable_ker c h.1 p
  refine ⟨k,fun n hn => ?_⟩
  rw [(growth c h p n).2.2]
  unfold powerDefect
  rw [hk n hn]

theorem free_growth {r : ℕ} (h : Coherent B.R N) (ha : FreeNear N p r) (n : ℕ) :
    powerSize c N p n = n * r := by
  obtain ⟨V,hv,he⟩ := (free_iff c h.1 p r).mp ha
  have := finite c h.1 p
  rw [← he p hv]
  exact (power_dimension _ (injective_of_free c ha) n).2

end Oka.Grauert.Curve
