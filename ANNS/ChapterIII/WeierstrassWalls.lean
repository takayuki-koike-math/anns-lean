module

public import ANNS.ChapterIII.WeierstrassCompactStack
public import ANNS.ChapterIII.WeierstrassPatchTests
public import ANNS.ChapterIII.WeierstrassPatchedProduct

/-! # Simultaneous subdivision over a compact base with patched coefficients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k : ℕ}
structure Wall (k : ℕ) where
  P : Base k → Polynomial ℝ
  n : ℕ
  monic : ∀ x, (P x).Monic ∧ (P x).natDegree = n
  coeff : ∀ j, Patch (fun x => (P x).coeff j)

def Wall.hit (w : Wall k) (x : Space k) := (w.P x.1).eval x.2 = 0

def flatWall (k : ℕ) (c : ℝ) : Wall k :=
  ⟨fun _ => Polynomial.X - Polynomial.C c,1,fun _ =>
    ⟨Polynomial.monic_X_sub_C _,by simp⟩,fun _ => Patch.const _⟩

theorem hit_level (c : ℝ) (x : Space k) : (flatWall k c).hit x ↔ x.2 - c = 0 := by
  simp [flatWall,Wall.hit]

variable {I : Type} [Finite I]

theorem CompactRules.walls (ih : CompactRules (Base k))
    {K : Set (Space k)} (hk : IsCompact K)
    {R : Base k → Base k → Prop} (hr : ∀ x, Rule x R) (W : I → Wall k) :
    ∃ D : Set (Space k), IsOpen D ∧ K ⊆ D ∧
      ∃ ι : Type, ∃ T : Triangulation D ι, ∀ {x y : D}, Shared T x y →
        R x.val.1 y.val.1 ∧ ∀ i, (W i).hit x.val → (W i).hit y.val := by
  let _ := Fintype.ofFinite I
  obtain ⟨n,d,A,B,ha,hb,hh,hz,hc⟩ := patched_product (P := fun i => (W i).P)
    (n := fun i => (W i).n) (fun i => (W i).monic) (fun i => (W i).coeff)
  let a := fun x i => (A x i : ℂ)
  let b := fun i j y => (B i j y : ℂ)
  let Q (y z : Base k) := (∀ t, test a b t y = 0 ↔ test a b t z = 0) ∧
    (∀ j, pairTest a j y = 0 ↔ pairTest a j z = 0)
  obtain ⟨V,ho,hs,κ,T,ht⟩ := ih _ (hk.image continuous_fst) (fun y z => R y z ∧ Q y z)
    (fun x _ => (hr x).and (patch_tests ha hb x))
  have ca : Continuous (family V a) :=
    continuous_pi fun i => (Complex.continuous_ofReal.comp (ha i).continuous).comp continuous_subtypeVal
  have cb : ∀ i j, Continuous (marks V b i j) :=
    fun i j => (Complex.continuous_ofReal.comp (hb i j).continuous).comp continuous_subtypeVal
  have ht' (t) : OnFaces T {y : V | test a b t y.val = 0} := by
    refine ⟨?_,fun e => ((ht e).2.1 t).mp⟩
    have hp : AnalyticOnNhd ℝ (fun w : (Fin n → ℂ) × (I → Fin d → ℂ) =>
        test (V := (Fin n → ℂ) × (I → Fin d → ℂ)) Prod.fst (fun i j p => p.2 i j) t w) univ := by
      intro x _
      apply analytic_test
      · exact fun i => ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℝ] ℂ).analyticAt _).comp
          ((ContinuousLinearMap.fst ℝ (Fin n → ℂ) (I → Fin d → ℂ)).analyticAt _)
      intro i j
      exact ((ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℝ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj i : (I → Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).analyticAt _).comp
          ((ContinuousLinearMap.snd ℝ (Fin n → ℂ) (I → Fin d → ℂ)).analyticAt _))
    have hh' : Continuous (fun y : V => test a b t y.val) := by
      have cc := (continuous_iff_continuousAt.mpr (fun x => (hp x (mem_univ _)).continuousAt)).comp
        (ca.prodMk (continuous_pi fun i => continuous_pi fun j => cb i j))
      obtain ⟨s,m⟩ := t
      cases s <;> exact cc
    exact isClosed_eq hh' continuous_const
  have hq (j) : OnFaces T {y : V | pairTest a j y.val = 0} := by
    have hp : Continuous (fun w : Fin n → ℂ => pairTest id j w) :=
      continuous_iff_continuousAt.mpr fun x => (analytic_pairTest (a := id)
        (fun i => (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℝ] ℂ).analyticAt x) j).continuousAt
    exact ⟨isClosed_eq (hp.comp ca) continuous_const,fun e => ((ht e).2.2 j).mp⟩
  have hd := height_data ca cb (fun y => hh y.val) (reduce_tests ht').2 hq
  obtain ⟨U,hU,hK,sub,τ,S,hS⟩ := stack_around ho T (height_continuous ca)
    (fun y => heights_monotone _) hd.collisions (hk.image continuous_fst) hs isOpen_univ
  refine ⟨_,hU.prod isOpen_univ,fun x hx => ⟨hK ⟨x,hx,rfl⟩,trivial⟩,τ,S,?_⟩
  intro x y hxy
  let p : V := ⟨x.val.1,sub x.property.1⟩
  let q : V := ⟨y.val.1,sub y.property.1⟩
  obtain ⟨hpq,he⟩ := hS hxy
  refine ⟨(ht hpq).1,?_⟩
  intro j hj
  have hroot : (p,(x.val.2 : ℂ)) ∈ locus (family V a) := hz j _ _ hj
  obtain ⟨i,hi⟩ := height_at_root hroot
  change x.val.2 = height (family V a) i p at hi
  have hi' : y.val.2 = height (family V a) i q := he i hi
  have hval : cutValue (marks V b) j p (x.val.2 : ℂ) = 0 := (hc j _ _).mp hj
  rw [hi] at hroot hval
  apply (hc j y.val.1 y.val.2).mpr
  rw [hi']
  exact ((hd.onCut i j).shared hpq ⟨hroot,hval⟩).2

end ANNS.ChapterIII.Triangulations.WeierstrassLift
