module

public import Oka.UniformGerms
public import Oka.UniformLayers

/-! Finite type of the source in a finite presentation needs no coherence hypothesis on the ring. We use the coordinate argument from SteinRows. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank Presentation
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)

theorem tuples_finite : (tuples R I).IsFiniteType := by
  apply Thickening.finite_of
  intro p
  let e (j : I) : Sec (tuples R I) ⊤ := Pi.single (M := fun _ : I => Coeff R ⊤) j (1 : Coeff R ⊤)
  refine ⟨⊤,trivial,I,inferInstance,e,?_⟩
  intro W i t x hx
  refine ⟨W,le_rfl,hx,(Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨(show Row R I W from t),?_⟩⟩
  rw [rst_id]
  change (∑ j, t j • cut i (Pi.single (M := fun _ : I => Coeff R ⊤) j (1 : Coeff R ⊤))) = (show Row R I W from t)
  funext u
  rw [Finset.sum_apply,Finset.sum_eq_single u]
  · simp [cut]
  · intro j _ hj
    simp [cut,Pi.single_eq_of_ne (Ne.symm hj)]
  · simp
end Oka.Grauert.Uniformity
