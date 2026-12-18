module

public import Oka.TraceIdealPoint

/-! Stalk computation of the ideal subsheaf without a finite type hypothesis on the module or generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily JetInterpolation StalkModule _root_.Oka.Grauert.Uniformity
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (c : ℂ →+* Coeff S ⊤) (M : SheafOfModules.{0} S) {P : Ideals S}
variable {U : Opens Y} {p : Y} {I : Type} {a : I → Coeff S U}

theorem product (h : Defines P a) (hp : p ∈ U) :
    stalkImage c (condition c (part c P M)) p = part c P M p := by
  let _ := structureAt c M p
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact into_condition c _ z
  change P p • (⊤ : Submodule (StalkRing.stalk S p) (G c M p)) ≤ _
  rw [h p hp,Nullstellensatz.generated,Submodule.smul_le]
  intro z hz x _
  induction hz using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨V,k,hv,s,rfl⟩ := ComplexStalk.repr x hp
    change StalkModule.act (StalkRing.germ S hp (a j)) (ComplexStalk.germ c M hv s) ∈ _
    rw [← StalkRing.restrict S k hv (a j),act_germ]
    refine into c _ _ ?_ hv
    intro y hy
    let _ := structureAt c M y
    rw [← act_germ]
    exact Submodule.smul_mem_smul ((h.restrict k).mem hy j) Submodule.mem_top
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add z w _ _ tz tw => rw [add_smul]; exact Submodule.add_mem _ tz tw
  | smul b z _ t => rw [smul_assoc]; exact Submodule.smul_mem _ b t

theorem presents (l : Local P) : Presents c P (proj c P M) := by
  refine ⟨inferInstance,fun p x => ?_⟩
  obtain ⟨U,hp,I,_,a,h⟩ := l p
  rw [← product c M h hp]
  exact ComplexStalk.exact c p (ShortComplex.exact_cokernel (incl c P M)) x
end Oka.Grauert.TraceIdeal
