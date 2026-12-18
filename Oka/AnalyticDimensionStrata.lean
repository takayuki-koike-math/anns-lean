module

public import Oka.AnalyticDimensionPrime
public import Oka.ThirdInduction

/-! Analyticity of the dimension loci. The part of smaller dimension is locally contained in an analytic germ of smaller dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm Weak
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

open scoped ENat

theorem off (h : AnalyticSetAt Z a) (e : a ∉ Z) : dim Z a = ⊥ := by
  have m : (1 : HolGerm V) ∈ Third.ideal Z a :=
    (mem_ideal (f := fun _ => 1) (a := a) analyticAt_const).mpr
      ((analytic_away h e).mono fun _ u t => (u t).elim)
  change ringKrullDim (HolGerm V ⧸ Third.ideal Z a) = ⊥
  rw [Ideal.eq_top_of_isUnit_mem _ m isUnit_one]
  exact ringKrullDim_eq_bot_of_subsingleton

def above (Z : Set V) (d : WithBot ℕ∞) := {z | d ≤ dim Z z}

variable [FiniteDimensional ℂ V] {d : WithBot ℕ∞}

theorem strata (hZ : AnalyticSetAt Z a) (hd : ⊥ < d) :
    AnalyticSetAt (above Z d) a ∧
      ∃ L : Set V, AnalyticSetAt L a ∧ dim L a < d ∧ ∀ᶠ z in 𝓝 a,
        z ∈ Z → dim Z z < d → z ∈ L := by
  have hw : WellFounded ((· > ·) : Ideal (HolGerm V) → Ideal (HolGerm V) → Prop) :=
    IsNoetherian.wf (HolGerm.noetherian V)
  generalize e : Third.ideal Z a = I
  induction I using hw.induction generalizing Z with
  | h I ih =>
    subst I
    by_cases l : dim Z a < d
    · have k : ∀ᶠ z in 𝓝 a, dim Z z < d := by
        by_cases t : a ∈ Z
        · filter_upwards [upper hZ t,analytic_near hZ] with z hz h
          by_cases e : z ∈ Z
          · exact lt_of_le_of_lt (hz e) l
          rwa [off h e]
        filter_upwards [analytic_away hZ t,analytic_near hZ] with z hz h
        rwa [off h hz]
      exact ⟨analytic_congr (analytic_empty a) (k.mono fun _ hz =>
        ⟨False.elim,fun t => (hz.not_ge t).elim⟩),Z,hZ,l,Eventually.of_forall fun _ t _ => t⟩
    have u := le_of_not_gt l
    have ha : a ∈ Z := by
      by_contra t
      exact l ((off hZ t).trans_lt hd)
    by_cases hp : (Third.ideal Z a).IsPrime
    · refine ⟨analytic_congr hZ ?_,∅,analytic_empty a,
        (off (analytic_empty a) (Set.notMem_empty _)).trans_lt hd,?_⟩
      · filter_upwards [prime_constant hZ ha hp,analytic_near hZ] with z hz h
        refine ⟨fun t => u.trans (hz t).symm.le,fun k => ?_⟩
        by_contra t
        exact ((off h t).trans_lt hd).not_ge k
      filter_upwards [prime_constant hZ ha hp] with z hz t h using (l ((hz t).symm.trans_lt h)).elim
    obtain ⟨P,Q,hP,hQ,p,q,e⟩ := split_nonprime hZ ha hp
    obtain ⟨s,U,b,m,r⟩ := ih _ p hP rfl
    obtain ⟨t,W,c,n,k⟩ := ih _ q hQ rfl
    have dimE : ∀ᶠ z in 𝓝 a, dim Z z = max (dim P z) (dim Q z) :=
      e.eventually_nhds.mono fun z hz => (dim_congr hz).trans (dim_union P Q z)
    refine ⟨analytic_congr (image_union s t) ?_,U ∪ W,image_union b c,?_,?_⟩
    · filter_upwards [dimE] with z hz
      change d ≤ dim P z ∨ d ≤ dim Q z ↔ d ≤ dim Z z
      rw [hz,le_max_iff]
    · rw [dim_union]
      exact max_lt m n
    filter_upwards [dimE,e,r,k] with z hz h zr zk v w
    rw [hz,max_lt_iff] at w
    exact Or.imp (fun i => zr i w.1) (fun i => zk i w.2) (h.mp v)
end Oka.Grauert.AnalyticDimension
