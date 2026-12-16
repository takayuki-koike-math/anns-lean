module

public import Oka.CutSeminorms
public import Mathlib.RingTheory.Filtration
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! An algebraic test for closed relations. Modulo each power of the maximal ideal, null families must admit a representation by finitely many scalar null sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {c : ℂ →+* R} {P : Submodule R M} {Q : Submodule R N}
variable {x y : ℕ → M} {I : Type} [Fintype I]



def Approx (c : ℂ →+* R) (P : Submodule R M) (x : ℕ → M) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (v : J → M) (w : ℕ → J → ℂ),
    Tendsto w atTop (𝓝 0) ∧ ∀ n, x n - ∑ j, c (w n j) • v j ∈ P

namespace Approx

theorem of_mem (h : ∀ n, x n ∈ P) : Approx c P x :=
  ⟨Empty,inferInstance,Empty.elim,0,tendsto_const_nhds,fun n => by simpa using h n⟩

theorem basic (Q' : Ideal R) {f : ℕ → ℂ} (h : Tendsto f atTop (𝓝 0)) : Approx c Q' (fun n => c (f n)) := by
  exact ⟨Unit,inferInstance,fun _ => 1,fun n _ => f n,tendsto_pi_nhds.mpr (fun _ => h),
    fun n => by simp⟩

theorem add (h : Approx c P x) (k : Approx c P y) : Approx c P (fun i => x i + y i) := by
  obtain ⟨J,fJ,u,a,ha,hx⟩ := h
  obtain ⟨K,fK,v,b,hb,hy⟩ := k
  refine ⟨J ⊕ K,inferInstance,Sum.elim u v,fun n => Sum.elim (a n) (b n),
    tendsto_pi_nhds.mpr ?_,fun n => ?_⟩
  · rintro (j|k)
    · exact tendsto_pi_nhds.mp ha j
    · exact tendsto_pi_nhds.mp hb k
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    rw [add_sub_add_comm]
    exact P.add_mem (hx n) (hy n)

theorem sum {z : I → ℕ → M} (h : ∀ i, Approx c P (z i)) :
    Approx c P (fun n => ∑ i, z i n) := by
  suffices ∀ s : Finset I, Approx c P (fun n => ∑ i ∈ s, z i n) from this _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact of_mem fun _ => by simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem map (h : Approx c P x) (f : M →ₗ[R] N) (hf : ∀ m ∈ P, f m ∈ Q) :
    Approx c Q (fun n => f (x n)) := by
  obtain ⟨J,fJ,u,a,ha,hx⟩ := h
  refine ⟨J,fJ,fun j => f (u j),a,ha,fun n => ?_⟩
  simpa only [map_sub,map_sum,map_smul] using hf _ (hx n)

theorem constant {a : M} (h : Approx c P (fun _ => a)) : a ∈ P := by
  obtain ⟨J,fJ,u,w,hw,he⟩ := h
  let b (x : J → ℂ) := ∑ j, c (x j) • u j
  let L : Submodule ℂ (J → ℂ) := {
    carrier := {x | b x ∈ P}
    zero_mem' := by simp [b]
    add_mem' := by
      intro x y hx hy
      simpa only [mem_ofPred_eq,b,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib] using
        P.add_mem (show b x ∈ P from hx) (show b y ∈ P from hy)
    smul_mem' := by
      intro r x hx
      simpa only [mem_ofPred_eq,b,Pi.smul_apply,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]
        using P.smul_mem (c r) (show b x ∈ P from hx) }
  have hv : Tendsto (fun n => w 0 - w n) atTop (𝓝 (w 0)) := by
    simpa using (tendsto_const_nhds (x := w 0)).sub hw
  have hm : b (w 0) ∈ P := L.isClosed_of_finiteDimensional.mem_of_tendsto hv
    (Eventually.of_forall fun n => by
      change b (w 0 - w n) ∈ P
      have e := P.sub_mem (he n) (he 0)
      rw [sub_sub_sub_cancel_left] at e
      simpa only [b,Pi.sub_apply,map_sub,sub_smul,Finset.sum_sub_distrib] using e)
  exact (P.sub_mem_iff_left hm).mp (he 0)

end Approx

/-- A difference from a fixed element that lies in the relation submodule
for all indices detects the fixed element itself. -/
theorem krull_rows [IsNoetherianRing R] [IsLocalRing R] (m : Ideal R) (hm : m ≠ ⊤)
    (P : Submodule R (I → R)) (v : I → R) (x : ℕ → I → R)
    (hx : ∀ k : ℕ, ∀ i, Approx c (m^k) (fun n => x n i))
    (h : ∀ n, v - x n ∈ P) : v ∈ P := by
  classical
  apply (Submodule.Quotient.mk_eq_zero P).mp
  let M := (I → R) ⧸ P
  change P.mkQ v ∈ (⊥ : Submodule R M)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing m hm,Submodule.mem_iInf]
  intro k
  let Q : Submodule R M := m^k • (⊤ : Submodule R M)
  let e (i : I) := P.mkQ (Pi.single i (1:R))
  let b (i : I) := LinearMap.toSpanSingleton R M (e i)
  have he (y : I → R) : (∑ i, b i (y i)) = P.mkQ y := by
    have eq : (∑ i, y i • (Pi.single i (1:R) : I → R)) = y := by
      funext i
      rw [Finset.sum_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
      · simp
    exact (show (∑ i, b i (y i)) = P.mkQ (∑ i, y i • (Pi.single i (1:R) : I → R)) by
      simp only [b,e,LinearMap.toSpanSingleton_apply,map_sum,map_smul]).trans (congrArg _ eq)
  have ha : Approx c Q (fun n => ∑ i, b i (x n i)) :=
    Approx.sum (z := fun i n => b i (x n i)) fun i =>
      (hx k i).map (b i) (fun _ hu => Submodule.smul_mem_smul hu (Submodule.mem_top (x := e i)))
  have eq (n : ℕ) : (∑ i, b i (x n i)) = P.mkQ v := by
    rw [he]
    have eq : P.mkQ (v - x n) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (h n)
    rw [map_sub,sub_eq_zero] at eq
    exact eq.symm
  simp only [eq] at ha
  exact ha.constant

end Oka.Grauert.Cut
