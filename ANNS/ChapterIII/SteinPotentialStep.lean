module

public import ANNS.ChapterIII.SteinTuplePotential

/-! # ANNS III.2.157. Extending a strict potential by regularized maxima -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert Oka.Transfer
open Strict ANNS.RegularizedMax
variable {X I J : Type} [TopologicalSpace X] {A : Functions X}
variable {x : X} {v w : X → ℝ} {K L : Set X}
variable [Fintype I] [Fintype J] {s : I → A.Global}
variable {E : ShellTower A} {n : ℕ}

theorem PositiveAt.regMax (M : Kernel 1) (p : PositiveAt A v x) (q : PositiveAt A w x) :
    PositiveAt A (fun y => M.regularized (v y,w y)) x := by
  obtain ⟨a,S,F,o,u,k,e⟩ := p.smooth
  obtain ⟨T,G,b,t,l,d⟩ := (in_any (stable_smooth ∞) a).mp q.smooth
  constructor
  · refine ⟨a,S ∩ T,fun z => M.regularized (F z,G z),o.inter b,⟨u,t⟩,?_,?_⟩
    · exact M.contDiff_regularized.comp_contDiffOn
        (ContDiffOn.prodMk (ContDiffOn.mono k inter_subset_left) (ContDiffOn.mono l inter_subset_right))
    · filter_upwards [e,d] with y hy hy'
      exact congrArg M.regularized (Prod.ext hy hy')
  · obtain ⟨U,f,i,j,⟨r,hf⟩,m⟩ := (strict_joint_any a).mp p.strict
    obtain ⟨V,g,i',j',⟨r',hg⟩,m'⟩ := (strict_joint_any a).mp q.strict
    refine (strict_joint_any a).mpr
      ⟨U ∩ V,fun z => M.regularized (f z,g z),i.inter i',⟨j,j'⟩,⟨?_,?_⟩,?_⟩
    · exact (M.contDiff_regularized.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp_contDiffOn
        (ContDiffOn.prodMk (r.mono inter_subset_left) (r'.mono inter_subset_right))
    · intro z hz
      exact regularized M (r.contDiffAt (i.mem_nhds hz.1)) (hf z hz.1)
        (r'.contDiffAt (i'.mem_nhds hz.2)) (hg z hz.2)
    · filter_upwards [m,m'] with y hy hy'
      exact congrArg M.regularized (Prod.ext hy hy')

/-- On the new compact set choose finitely many global holomorphic
    coordinates, and append powers of the functions protecting its outer
    shell. Increasing the power does not increase the bound on the inside. -/
theorem shell_potential (a : IsStein A) (E : ShellTower A) (n : ℕ) (c d : ℝ) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x ∈ E.C (n+2), PositiveAt A u x) ∧
      (∀ x ∈ E.C n, u x < c) ∧ ∀ x ∈ E.shell n, d < u x := by
  let P := E.P n
  let Q := E.P (n+1)
  obtain ⟨B,b⟩ := (E.compact n).bddAbove_image (tupleNorm_continuous Q.s).continuousOn
  let C := c - B - Fintype.card P.I - 1
  obtain ⟨m,h⟩ := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 6 by norm_num)).eventually
    (eventually_gt_atTop (d - C)) |>.exists
  let s := Sum.elim Q.s (peakPowers P m)
  have r : Ready s (E.C (n+2)) := by
    rw [← E.outside (n+1)]
    exact Q.ready.more Sum.inl (fun _ => rfl)
  refine ⟨fun x => tupleNorm s x + C,(tupleNorm_continuous s).add continuous_const,
    fun x hx => (tupleNorm_positive a r hx).add C,?_,?_⟩
  · intro x hx
    have l : tupleNorm Q.s x ≤ B := b ⟨x,hx,rfl⟩
    have e := peakPowers_bound P m (E.inside n hx)
    dsimp only [s]
    rw [tupleNorm_sum]
    unfold C
    linarith
  · intro x hx
    have l := peakPowers_growth P m (E.protects n) hx
    dsimp only [s]
    rw [tupleNorm_sum]
    linarith [tupleNorm_nonneg Q.s x]

theorem potential_step (M : Kernel 1) (a : IsStein A) (E : ShellTower A) (n : ℕ)
    (t : Continuous v) (r : ∀ x ∈ E.C (n+1), PositiveAt A v x) :
    ∃ w : X → ℝ, Continuous w ∧ (∀ x ∈ E.C (n+2), PositiveAt A w x) ∧
      v ≤ w ∧ EqOn w v (E.C n) ∧ ∀ x ∈ E.shell n, n < w x := by
  obtain ⟨c,b⟩ := (E.compact n).bddBelow_image t.continuousOn
  obtain ⟨d,g⟩ := (E.shell_compact n).bddAbove_image t.continuousOn
  obtain ⟨u,k,p,i,l⟩ := shell_potential a E n (c - 2) (max (d+2) n)
  let w (x : X) := M.regularized (v x,u x)
  have j (x : X) : max (v x) (u x) ≤ w x := M.max_le_regularized (v x,u x)
  refine ⟨w,M.contDiff_regularized.continuous.comp (t.prodMk k),?_,
    fun x => (le_max_left _ _).trans (j x),?_,?_⟩
  · intro x hx
    by_cases h : x ∈ E.C (n+1)
    · exact (r x h).regMax M (p x hx)
    have z : x ∈ E.shell n := ⟨hx,fun e => h (interior_subset e)⟩
    have e : 2 * 1 < u x - v x := by
      have s : v x ≤ d := g ⟨x,z,rfl⟩
      linarith [(le_max_left _ _).trans_lt (l x z)]
    apply (p x hx).congr
    filter_upwards [(k.sub t).continuousAt.eventually (lt_mem_nhds e)] with y hy
    exact (M.regularized_eq_snd (s := (v y,u y)) hy).symm
  · intro x hx
    have s : c ≤ v x := b ⟨x,hx,rfl⟩
    exact M.regularized_eq_fst (s := (v x,u x)) (by dsimp; linarith [i x hx])
  · intro x hx
    exact ((le_max_right _ _).trans_lt (l x hx)).trans_le ((le_max_right _ _).trans (j x))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

