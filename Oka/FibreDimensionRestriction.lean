module

public import Oka.FibreDimensionLocalRing
public import Oka.AnalyticSpaceOpenSpace

/-! Dimension of a fibre is local on the source. Analyticity of a locus can be checked on arbitrary small Stein open parts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

theorem open_dimension (j : W ⟶ X) (h : OpenImmersion j) (f : X ⟶ Y) (w : W) :
    dimension (j ≫ f) w = dimension f (j.base w) := by
  rw [dimension_eq,dimension_eq]
  let e := RingEquiv.ofBijective (j.stalkMap w) (h.stalk w)
  apply Eq.symm
  apply ringKrullDim_eq_of_ringEquiv
  apply Ideal.quotientEquiv _ _ e
  rw [Ideal.map_map]
  have c : (j ≫ f).stalkMap w = (j.stalkMap w).comp (f.stalkMap (j.base w)) :=
    RingHom.ext (compose_at j f w)
  rw [c]
  rfl

theorem analytic_on_stein {E : Set X} (h : ∀ U : Opens X,
    IsStein (OpenPart.space U).A → AnalyticSubset (OpenPart.space U).A
      ((OpenPart.inclusion U).base ⁻¹' E)) : AnalyticSubset X.A E := by
  intro x
  obtain ⟨U,_,hx,s⟩ := X.atlas x ⊤ trivial
  obtain ⟨V,hv,n,t,r⟩ := h U s (⟨x,hx⟩ : U)
  refine ⟨Open.up U V,⟨⟨x,hx⟩,hv,rfl⟩,n,t,?_⟩
  rintro ⟨_,z,hz,rfl⟩
  exact r ⟨z,hz⟩

theorem local_reduction (d : ℕ)
    (h : ∀ {W : AnalyticSpace}, IsStein W.A → ∀ g : W ⟶ Y,
      AnalyticSubset W.A {w | d < dimension g w}) (f : X ⟶ Y) :
    AnalyticSubset X.A {x | d < dimension f x} := by
  apply analytic_on_stein
  intro U s
  have t := h s (OpenPart.inclusion U ≫ f)
  simp only [open_dimension (OpenPart.inclusion U) (OpenPart.immersion U)] at t
  exact t
end Oka.Grauert.AnalyticSpace.FibreDimension
