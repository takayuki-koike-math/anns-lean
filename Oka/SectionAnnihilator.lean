module

public import Oka.ConstantSections

/-! An annihilating polynomial on each section, without assuming a reduced action of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R}
open Polynomial


theorem FiniteConstants.annihilator (h : FiniteConstants (B := B) N) (b : B.Calculus)
    (p : U) (x : Coeff B.R U) (s : Sec N U) :
    ∃ z : Coeff B.R U, z • s = 0 ∧ ∃ P : ℂ[X], P ≠ 0 ∧
      ∀ y : U, B.ev y z = P.eval (B.ev y x) := by
  let _ := h.noetherian b p
  let v (n : ℕ) := x^n • s
  obtain ⟨S,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := constants B U) (range v)).mp (IsNoetherian.noetherian _)
  choose n hn using fun j : S => hs j.property
  let m := Finset.univ.sup n
  have hv : v (m+1) ∈ Submodule.span (constants B U) (range (fun j : S => v (n j))) := by
    have h' : range (fun j : S => v (n j)) = ↑S := by
      ext a
      constructor
      · rintro ⟨j,rfl⟩
        change v (n j) ∈ S
        rw [hn]
        exact j.property
      · intro ha
        exact ⟨⟨_,ha⟩,hn _⟩
    rw [h',← he]
    exact Submodule.subset_span (mem_range_self _)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
  choose c hc using fun j => (a j).property
  let Q := ∑ j, C (c j) * X ^ n j
  have hQ : Q.natDegree ≤ m := natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_X_pow_le _ _).trans (Finset.le_sup hj)
  have hd : Q.degree < (↑(m+1) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hQ)
  refine ⟨x^(m+1) - ∑ j, (a j).val * x^n j,?_,X^(m+1) - Q,(monic_X_pow_sub hd).ne_zero,?_⟩
  · rw [sub_smul,Finset.sum_smul,sub_eq_zero]
    simp only [mul_smul]
    exact ha.symm
  · intro y
    simp only [Q,map_sub,map_pow,map_sum,map_mul,hc,eval_sub,eval_pow,eval_X,eval_finsetSum,
      eval_mul,eval_C]


variable [Fintype I] [Fintype J]

theorem FiniteConstants.avoid (h : FiniteConstants (B := B) N) (b : B.Calculus)
    (hp : p ∈ U) (x : B.Global) (s : Sec N U) :
    ∃ z : Coeff B.R U, z • s = 0 ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, B.val x y ≠ B.val x p → B.ev ⟨y,hy⟩ z ≠ 0 := by
  obtain ⟨z,hz,Q,hQ,eq⟩ := h.annihilator b ⟨p,hp⟩ (ρ B.R le_top x) s
  let S := {t | Q.IsRoot t} \ {B.val x p}
  have closed : IsClosed S := ((finite_setOfPred_isRoot hQ).sdiff).isClosed
  refine ⟨z,hz,?_⟩
  filter_upwards [(B.continuous x).continuousAt.preimage_mem_nhds
    (closed.isOpen_compl.mem_nhds (show B.val x p ∈ Sᶜ from fun a => a.2 rfl))]
    with y hy hu ne
  rw [eq,B.res]
  exact fun e => hy ⟨e,ne⟩

theorem FiniteConstants.separate (h : FiniteConstants (B := B) N)
    (b : B.Calculus) {c : J → B.Global} (hc : B.Coordinates c W)
    (hw : p ∈ W) (hp : p ∈ U) (s : I → Sec N U) :
    ∃ z : J → Coeff B.R U, (∀ j i, z j • s i = 0) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, y ≠ p → ∃ j, B.ev ⟨y,hy⟩ (z j) ≠ 0 := by
  let _ : CommRing (Coeff B.R U) :=
    { (inferInstance : Ring (Coeff B.R U)) with
      mul_comm := fun x y => B.ext fun p => by rw [map_mul,map_mul,mul_comm] }
  choose u hu he using fun j i => h.avoid b hp (c j) (s i)
  refine ⟨fun j => ∏ i, u j i,?_,?_⟩
  · intro j i
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem (u j) (Finset.mem_univ i)
    change (∏ k, u j k) • s i = 0
    rw [ha,mul_comm,mul_smul,hu,smul_zero]
  filter_upwards [W.isOpen.mem_nhds hw,eventually_all.mpr (fun j =>
    eventually_all.mpr (he j))] with y hy e h' ne
  have hd : ∃ j, B.val (c j) y ≠ B.val (c j) p := by
    by_contra! hx
    exact ne (hc.inj hy hw (funext hx))
  obtain ⟨j,hj⟩ := hd
  refine ⟨j,?_⟩
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => e j i h' hj

end Oka.Grauert
