module

public import Oka.RelativeFlatnessMatrix

/-! Local finite generation of the stalkwise projectivity ideal on a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

theorem eventually_matrix (H : IsStein X.A) (m : Coherent X.R M) (x : X) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (T : J → I → Coeff X.R ⊤),
      ∀ᶠ y in 𝓝 x, obstructionIdeal M y = matrixIdeal X T y := by
  obtain ⟨I,i,s,u⟩ := cover H m x
  obtain ⟨J,j,t,v⟩ := cover H (relations_coherent m s) x
  refine ⟨I,J,i,j,rowMap s t,?_⟩
  filter_upwards [u,v] with y a b
  ext r
  exact (obstruction_matrix s t a b r).trans (matrix_mem X _ _ _).symm

theorem local_congr {P : IdealFamily.Ideals X.R}
    (h : ∀ x : X, ∃ Q : IdealFamily.Ideals X.R, IdealFamily.Local Q ∧
      ∀ᶠ y in 𝓝 x, P y = Q y) : IdealFamily.Local P := by
  intro x
  obtain ⟨Q,t,e⟩ := h x
  obtain ⟨U,hx,I,i,v,d⟩ := t x
  obtain ⟨W,w,k,r⟩ := mem_nhds_iff.mp (show {y | P y = Q y} ∈ 𝓝 x from e)
  let V : Opens X := U ⊓ ⟨W,k⟩
  have a : V ≤ U := inf_le_left
  refine ⟨V,⟨hx,r⟩,I,i,fun j => ρ X.R a (v j),?_⟩
  intro y hy
  exact (show P y = Q y from w hy.2).trans ((d.restrict a) y hy)

theorem obstruction_local (H : IsStein X.A) (m : Coherent X.R M) :
    IdealFamily.Local (obstructionIdeal M) := by
  apply local_congr
  intro x
  obtain ⟨I,J,i,j,T,t⟩ := eventually_matrix H m x
  exact ⟨_,matrix_local X T,t⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
