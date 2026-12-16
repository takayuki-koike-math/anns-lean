module

public import Oka.ReductionFinite

/-! Local relations in the reduction are obtained by projecting relations of the
lifted generators together with generators of the ideal times the module. -/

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


variable [Fintype I] [Fintype J]

theorem refine_all {V : I → Opens X} (hp : p ∈ U) (h : ∀ i, p ∈ V i) :
    ∃ W : Opens X, W ≤ U ∧ p ∈ W ∧ ∀ i, W ≤ V i := by
  have ht : ∀ᶠ x in 𝓝 p, ∀ i, x ∈ V i :=
    eventually_all.mpr (fun i => (V i).isOpen.mem_nhds (h i))
  obtain ⟨B,hb,ho,hx⟩ := mem_nhds_iff.mp ht
  exact ⟨U ⊓ ⟨B,ho⟩,inf_le_left,⟨hp,hx⟩,fun i _ hy => hb hy.2 i⟩

theorem lift_rows (s : I → Sec (D.graded M) U) (hp : p ∈ U) :
    ∃ (W : Opens X) (i : W ≤ U), p ∈ W ∧ ∃ t : I → Sec M W,
      ∀ j, D.q M W (t j) = rst _ i (s j) := by
  choose V k hv a ha using fun i => D.q_lift (s i) p hp
  obtain ⟨W,i,hw,l⟩ := refine_all hp hv
  exact ⟨W,i,hw,fun j => rst M (l j) (a j),
    fun j => by rw [D.q_res,ha,rst_rst]⟩

theorem lift_coeff (a : I → Coeff A.R U) (hp : p ∈ U) :
    ∃ (W : Opens X) (i : W ≤ U), p ∈ W ∧ ∃ b : I → Coeff R W,
      ∀ j, D.map W (b j) = ρ A.R i (a j) := by
  choose V k hv t ht using fun i => D.onto (a i) p hp
  obtain ⟨W,i,hw,l⟩ := refine_all hp hv
  refine ⟨W,i,hw,fun j => ρ R (l j) (t j),fun j => ?_⟩
  rw [D.map_res,show D.map _ (t j) = _ from ht j,Transfer.rr]

theorem q_sum (s : I → Sec M U) (i : W ≤ U) (a : I → Coeff R W) :
    D.q M W (∑ j, a j • rst M i (s j)) =
      ∑ j, D.map W (a j) • rst _ i (D.q M U (s j)) := by
  simp only [map_sum,D.q_smul,D.q_res]

theorem combined {V : Opens X} (s : I → Sec (D.graded M) U)
    (g : I ⊕ J → Sec M V) (i : V ≤ U)
    (he : ∀ j, D.q M V (g (.inl j)) = rst _ i (s j))
    (hz : ∀ j, D.q M V (g (.inr j)) = 0)
    (k : W ≤ V) (a : I ⊕ J → Coeff R W) (ha : Equation M g k a) :
    Equation (D.graded M) s (k.trans i) (fun j => D.map W (a (.inl j))) := by
  unfold Transfer.Equation at ha ⊢
  have h := congrArg (D.q M W) ha
  rw [D.q_sum,Fintype.sum_sum_type] at h
  simpa only [he,hz,rst_zero,rst_rst,smul_zero,Finset.sum_const_zero,add_zero,map_zero] using h

theorem graded_solved (hM : Coherent R M) (s : I → Sec (D.graded M) U)
    (p : X) (hp : p ∈ U) :
    Solved A.R U p I (fun i => Equation (D.graded M) s i) := by
  obtain ⟨V,i,hv,t,ht⟩ := D.lift_rows s hp
  obtain ⟨Y,hy,J,fj,u,hu⟩ := generating (D.part_finite hM.1) p
  let Z := V ⊓ Y
  let j : Z ≤ V := inf_le_left
  let k : Z ≤ Y := inf_le_right
  let g : I ⊕ J → Sec M Z := Sum.elim (fun l => rst M j (t l))
    (fun l => (rst (D.part M) k (u l)).val)
  have he (l) : D.q M Z (g (.inl l)) = rst _ (j.trans i) (s l) := by
    change D.q M Z (rst M j (t l)) = _
    rw [D.q_res,ht,rst_rst]
  have hz (l) : D.q M Z (g (.inr l)) = 0 :=
    D.reduce_on _ (rst (D.part M) k (u l)).property
  obtain ⟨W,e,hw,L,fl,G,hG,hgen⟩ := solved M Z hM g p ⟨hv,hy⟩
  refine ⟨W,e.trans (j.trans i),hw,L,fl,fun l o => D.map W (G l (.inl o)),
    fun l => D.combined s g _ he hz e _ (hG l),?_⟩
  intro B l a ha x hx
  obtain ⟨T,r,hT,b,hb⟩ := D.lift_coeff a hx
  let v := ∑ o, b o • rst M ((r.trans l).trans e) (g (.inl o))
  have hq : D.q M T v = 0 := by
    unfold v
    simp only [map_sum,D.q_smul,D.q_res,he,hb,rst_rst]
    exact Equation.restrict _ ha r
  let w : Sec (D.part M) T := ⟨v,D.reduce_zero v hq⟩
  obtain ⟨Q,o,hQ,c,hc⟩ := hu.expand (((r.trans l).trans e).trans k) w x hT
  let d : I ⊕ J → Coeff R Q := Sum.elim (fun i => ρ R o (b i)) (fun j => -c j)
  have hd : Equation M g (((o.trans r).trans l).trans e) d := by
    have hc' := congrArg (action (D.inc M) Q) hc
    rw [map_sum] at hc'
    change (∑ a, c a • rst M ((((o.trans r).trans l).trans e).trans k) (u a).val) =
      rst M o v at hc'
    unfold v at hc'
    simp only [rst_sum,rst_smul,rst_rst] at hc'
    unfold Transfer.Equation
    rw [Fintype.sum_sum_type]
    change (∑ a, ρ R o (b a) • rst M (((o.trans r).trans l).trans e) (g (.inl a))) +
      (∑ a, -c a • rst M (((o.trans r).trans l).trans e) (rst M k (u a).val)) = 0
    simp only [neg_smul,Finset.sum_neg_distrib,rst_rst,hc',add_neg_cancel]
  obtain ⟨F,m,hF,y,hy'⟩ := hgen Q ((o.trans r).trans l) d hd x hQ
  refine ⟨F,(m.trans o).trans r,hF,fun z => D.map F (y z),fun z => ?_⟩
  have hh := congrArg (D.map F) (hy' (.inl z))
  simpa only [d,Sum.elim_inl,map_sum,map_mul,D.map_res,hb,Transfer.rr] using hh

theorem graded_coherent (hM : Coherent R M) : Coherent A.R (D.graded M) := by
  refine ⟨D.graded_finite hM.1,?_⟩
  intro U n φ
  exact kernel_of_solved _ _ φ (D.graded_solved hM _)

end Oka.Stein.Thickening
