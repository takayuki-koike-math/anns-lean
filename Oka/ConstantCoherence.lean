module

public import Oka.SectionAnnihilator
public import Oka.SectionGerms

/-! Coherence from uniform generation over constants. Annihilators supply relations on the punctured neighbourhood. -/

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
variable [Fintype I]


theorem FiniteConstants.solved (h : FiniteConstants (B := B) N) (b : IsStein B)
    (hp : p ∈ U) (s : I → Sec N U) : Solved B.R U p I (fun i => Equation N s i) := by
  obtain ⟨J,fJ,c,A,hA,hc⟩ := b.coordinates p
  obtain ⟨V,i,hv,L,fL,G,hG,hg⟩ := germ_generators b.calculus (hc.repr _ hA) s hp
  obtain ⟨z,hz,he⟩ := h.separate b.calculus hc hA hp s
  obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp he
  let W : Opens Y := V ⊓ ⟨P,ho⟩
  let k : W ≤ V := inf_le_left
  let u := k.trans i
  let D (j : J × I) (l : I) : Coeff B.R W := if j.2 = l then ρ B.R u (z j.1) else 0
  let F := Sum.elim (fun v => cut k (G v)) D
  refine ⟨W,u,⟨hv,hx⟩,L ⊕ J × I,inferInstance,F,?_,?_⟩
  · rintro (v|⟨j,l⟩)
    · exact Equation.restrict N (hG v) k
    · change Equation N s u (D (j,l))
      unfold Equation
      rw [Finset.sum_eq_single l]
      · simpa only [D,ite_true,rst_smul,rst_zero] using congrArg (rst N u) (hz j l)
      · intro x _ h'
        simp [D,Ne.symm h']
      · simp
  intro T j a ha y hy
  by_cases ey : y = p
  · subst y
    obtain ⟨Q,m,hq,d,hd⟩ := hg T (j.trans k) hy a ha
    refine ⟨Q,m,hq,Sum.elim d (fun _ => 0),fun x => ?_⟩
    rw [Fintype.sum_sum_type]
    simpa only [mix,F,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,cut,Transfer.rr]
      using (show mix G (m.trans (j.trans k)) d x = ρ B.R m (a x) from congrFun hd x)
  obtain ⟨r,hr⟩ := hP (j hy).2 (u (j hy)) ey
  obtain ⟨Q,m,hq,d,hd⟩ := local_inverse b hy (ρ B.R (j.trans u) (z r))
    (by rw [B.res]; exact hr)
  rw [Transfer.rr] at hd
  let d' (v : J × I) : Coeff B.R Q := if v.1 = r then ρ B.R m (a v.2) * d else 0
  refine ⟨Q,m,hq,Sum.elim (fun _ => 0) d',fun x => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [F,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single (r,x)]
  · simp only [D,d',ite_true,Transfer.rr,mul_assoc,hd,mul_one]
  · rintro ⟨t,l⟩ _ hn
    by_cases ht : t = r
    · subst t
      have hl : l ≠ x := fun e => hn (by rw [e])
      simp [D,hl]
    · simp [d',ht]
  · simp

theorem FiniteConstants.stein (h : FiniteConstants (B := B) N) (b : IsStein B) :
    Coherent B.R N := by
  refine ⟨h.finite,?_⟩
  intro V n φ
  apply kernel_of_solved
  exact fun _ hp => h.solved b hp _

theorem FiniteConstants.coherent (h : FiniteConstants (B := B) N) (b : Atlas B) :
    Coherent B.R N := by
  refine ⟨h.finite,?_⟩
  intro V n φ
  apply kernel_of_solved
  intro p hp
  obtain ⟨W,i,hw,hW⟩ := b p V hp
  exact solved_from_open i hw ((h.restrict W).stein hW) _

end Oka.Grauert
