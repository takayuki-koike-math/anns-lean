module

public import Oka.ReductionCoherence
public import Oka.SystemRelations

/-! Finite systems over the structure sheaf.  These describe the two finite
matrices retained at a given degree in descending a complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}


abbrev Row (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (I : Type) (U : Opens Y) :=
  I → Coeff R U

abbrev cut (i : V ≤ U) (a : Row R I U) : Row R I V := fun l => ρ R i (a l)

@[simp] theorem cut_cut (j : W ≤ V) (i : V ≤ U) (a : Row R I U) :
    cut j (cut i a) = cut (j.trans i) a := by
  funext l
  exact Transfer.rr j i _

@[simp] theorem cut_id (a : Row R I U) : cut le_rfl a = a := by
  funext l
  exact ρ_id _

variable [Fintype I]

def mix (g : I → Row R J U) (i : V ≤ U) (a : Row R I V) : Row R J V :=
  fun j => ∑ l, a l * ρ R i (g l j)

theorem mix_cut (g : I → Row R J U) (i : V ≤ U) (a : Row R I V) (j : W ≤ V) :
    cut j (mix g i a) = mix g (j.trans i) (cut j a) := by
  funext l
  simp only [mix,cut,map_sum,map_mul,Transfer.rr]

theorem mix_zero (g : I → Row R J U) (i : V ≤ U) : mix g i 0 = 0 := by
  ext l
  simp [mix]

theorem mix_neg (g : I → Row R J U) (i : V ≤ U) (a : Row R I V) :
    mix g i (-a) = -mix g i a := by
  funext l
  simp [mix,Finset.sum_neg_distrib]

theorem mix_mix [Fintype J] (g : I → Row R J U) (h : J → Row R L W)
    (i : U ≤ W) (k : V ≤ U) (a : Row R I V) :
    mix h (k.trans i) (mix g k a) = mix (fun l => mix h i (g l)) k a := by
  funext j
  simp only [mix,map_sum,map_mul,Transfer.rr,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem syzygies [Fintype J] (hr : Coherent R (SheafOfModules.unit R))
    (g : I → Row R J U) (hp : p ∈ U) :
    Solved R U p I (fun i a => mix g i a = 0) := by
  let t (j : J) (l : I) : Sec (SheafOfModules.unit R) U := g l j
  have e {V : Opens Y} (i : V ≤ U) (a : Row R I V) :
      (∀ j : J, Equation (SheafOfModules.unit R) (t j) i a) ↔ mix g i a = 0 :=
    ⟨fun h => funext h,fun h j => congrFun h j⟩
  obtain ⟨V,i,hv,L,fl,G,hG,gen⟩ := solved_all _ hr t p hp
  exact ⟨V,i,hv,L,fl,G,fun l => (e i _).mp (hG l),
    fun W k a h => gen W k a ((e (k.trans i) a).mpr h)⟩

/-- Simultaneous syzygies of a finite row, with auxiliary unknowns eliminated. -/
theorem eliminate_rows [Fintype J] [Fintype L]
    (hr : Coherent R (SheafOfModules.unit R)) (g : I → Row R L U)
    (b : J → Row R L U) (hp : p ∈ U) :
    Solved R U p I (fun i a => ∃ c, mix g i a = mix b i c) := by
  let m := Sum.elim g b
  have eq {V : Opens Y} (i : V ≤ U) (a : Row R (I ⊕ J) V) :
      mix m i a = mix g i (fun x => a (.inl x)) + mix b i (fun y => a (.inr y)) := by
    funext l
    exact Fintype.sum_sum_type _
  obtain ⟨V,i,hv,D,fD,G,hG,gen⟩ := syzygies hr m hp
  refine ⟨V,i,hv,D,fD,fun j l => G j (.inl l),?_,?_⟩
  · intro j
    refine ⟨-(fun y => G j (.inr y)),?_⟩
    rw [mix_neg,eq_neg_iff_add_eq_zero,← eq]
    exact hG j
  · rintro W k a ⟨c,hc⟩ q hq
    let d := Sum.elim a (-c)
    have hd : mix m (k.trans i) d = 0 := by
      rw [eq]
      change mix g _ a + mix b _ (-c) = 0
      rw [hc,mix_neg,add_neg_cancel]
    obtain ⟨T,j,ht,u,hu⟩ := gen W k d hd q hq
    exact ⟨T,j,ht,u,fun l => hu (.inl l)⟩

end Oka.Grauert
