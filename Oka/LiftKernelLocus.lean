module

public import Oka.LiftKernelRanks

/-! Equations for failure of the relation-lifting test, including over nonreduced rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable [Fintype I] [Fintype J] [Fintype K]

theorem rank_sum_lt (v : I → Row S J U) (w : J → Row S K V)
    (hp : p ∈ U) (hv : p ∈ V) (n : ℕ) :
    EquationsAt B {y | rowRank D v y + rowRank D w y < n} p := by
  have h (i : Fin (n+1)) := (rank_lt (LocalRank.relations D v) hp (i.val+1)).inter
    (rank_lt (LocalRank.relations D w) hv (n-i.val))
  apply (EquationsAt.finite_union h).congr
  filter_upwards with y
  simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,rowRank]
  constructor
  · rintro ⟨i,hi,hw⟩
    omega
  · intro t
    exact ⟨⟨rankAt B (LocalRank.relations D v) y,by omega⟩,
      Nat.lt_succ_self _,by dsimp only; omega⟩

theorem kernel_failure (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
    (hr : Coherent S (SheafOfModules.unit S)) (v : I → Row S J U) (hp : p ∈ U) :
    EquationsAt B {y | ¬ LiftsAt D v y} p := by
  obtain ⟨V,i,hv,L,fL,t,h⟩ := kernel_ranks D c b hc hr v hp
  apply (rank_sum_lt D t v hv hp (Fintype.card I)).congr
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  simp only [(h y hy).2]
  have := (h y hy).1
  omega
end Oka.Grauert.Perfect
