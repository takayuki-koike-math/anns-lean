module

public import Oka.ForsterFromCover
public import Oka.MinimalFrames

/-! Selection of a spanning tuple in the residue fibre from a finite list of global sections, allowing zero padding. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

theorem prune {E I W : Type} [Zero E] [Fintype I] [AddCommGroup W] [Module ℂ W]
    (f : E → W) (s : I → E) (g : Submodule.span ℂ (Set.range (f ∘ s)) = ⊤)
    (u : Module.finrank ℂ W ≤ n) :
    ∃ t : Fin n → E, Submodule.span ℂ (Set.range (f ∘ t)) = ⊤ := by
  obtain ⟨J,j,hj,e,l⟩ := exists_linearIndependent' ℂ (f ∘ s)
  let _ := Fintype.ofInjective j hj
  have q := e.trans g
  have b : Fintype.card J ≤ n :=
    (Module.finrank_eq_card_basis (Module.Basis.mk l q.ge)).symm.le.trans u
  let i := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb b)
  refine ⟨Function.extend i (s ∘ j) (fun _ => 0),top_unique (q.ge.trans
    (Submodule.span_mono ?_))⟩
  rintro _ ⟨k,rfl⟩
  exact ⟨i k,congrArg f (i.injective.extend_apply (s ∘ j) _ k)⟩

theorem constants (X : AnalyticSpace) : (X.T.map ⊤).comp X.scalars = X.atlas.scalars := by
  ext z
  apply X.A.ext
  intro y
  rw [X.atlas.ev_scalars,RingHom.comp_apply]
  exact (StalkRing.eval_germ X.T y.property _).symm.trans (X.residue_scalar y.val z)

abbrev number (M : SheafOfModules.{0} X.R) (x : X) := LocalRank.size X.T X.scalars M x

def BoundedBy (M : SheafOfModules.{0} X.R) (n : ℕ) : Prop := ∀ x : X, number M x ≤ n
end Oka.Grauert.Forster
