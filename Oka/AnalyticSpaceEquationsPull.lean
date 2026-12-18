module

public import Oka.AnalyticSpaceEquationsIdeal
public import Oka.AnalyticSpaceOpenBase

/-! Pulling back a finite system of equations along any morphism with image in its domain gives the scheme-theoretic inverse image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence
variable {W X Y Z : AnalyticSpace}
variable {I J : Type} [Fintype I] [Fintype J]

variable {F : ClosedIdeal Y} {U : Opens Y} {v : I → Coeff Y.R U}
variable (f : X ⟶ Y) (t : ∀ x, f.base x ∈ U)

def onSource (f : X ⟶ Y) (t : ∀ x, f.base x ∈ U) (s : Coeff Y.R U) : Coeff X.R ⊤ :=
  ρ X.R (show (⊤ : Opens X) ≤ pre f.base U from fun x _ => t x) (pull f.lift.σ U s)

theorem onSource_germ (s : Coeff Y.R U) (x : X) :
    global X.R x (onSource f t s) = f.stalkMap x (germ Y.R (t x) s) := by
  unfold onSource
  exact (StalkRing.restrict X.R _ (show x ∈ (⊤ : Opens X) from trivial) _).trans
    (pullAt_germ f.lift x (t x) s).symm

theorem inverse_equations (k : IdealFamily.Defines F.ideal v) :
    F.inverse f = zeroIdeal (fun i => onSource f t (v i)) := by
  apply ClosedIdeal.ext
  intro x
  change Ideal.map (f.stalkMap x) (F.ideal (f.base x)) = _
  rw [k _ (t x),Nullstellensatz.generated,Ideal.map_span,← Set.range_comp,zero_stalk]
  simp only [Function.comp_def,onSource_germ]

theorem open_inverse (F : ClosedIdeal Y) (h : OpenImmersion f) :
    OpenImmersion (F.map f) := h.stable (F.isPullback f).flip

theorem in_image (F : ClosedIdeal Y) (p : F.space)
    (h : F.inclusion.base p ∈ Set.range f.base) : p ∈ Set.range (F.map f).base := by
  obtain ⟨x,e⟩ := h
  have i : x ∈ (F.inverse f).locus := by
    rw [F.inverse_locus]
    exact show f.base x ∈ F.locus from e.symm ▸ p.property
  let z : (F.inverse f).space := (⟨x,i⟩ : (F.inverse f).locus)
  exact ⟨z,F.immersion.closed.injective ((base_apply (F.square f) z).symm.trans e)⟩
end Oka.Grauert.AnalyticSpace.Coordinates
