module

public import Oka.ForsterSteinModel
public import Oka.AnalyticSpaceMinimalEmbedding

/-! Embedding and finite global generation with the intrinsic cotangent-space bound as the only dimension hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

open IsLocalRing

def CotangentLE (X : AnalyticSpace) (d : ℕ) : Prop :=
  ∀ x : X, Module.finrank (ResidueField (X.LocalRing x)) (CotangentSpace (X.LocalRing x)) ≤ d

theorem charts_iff (X : AnalyticSpace) (d : ℕ) :
    ChartsLE X d ↔ CotangentLE X d := by
  constructor
  · intro h x
    obtain ⟨U,l,_,_,r,_,_,k⟩ := h x
    rw [← dimension_cotangent]
    exact (dimension_bound l k).trans r
  intro h x
  obtain ⟨U,l,V,j,m⟩ := minimal_embedding x
  exact ⟨U,l,Fin (embeddingDimension x),inferInstance,
    (Fintype.card_fin _).le.trans ((dimension_cotangent x).le.trans (h x)),V,j,m⟩

theorem CotangentLE.embedding (D : CotangentLE X d) (H : IsStein X.A) :
    ∃ f : X ⟶ Coordinates.space (Fin (6*d+3)), ClosedImmersion f :=
  Forster.embedding H ((charts_iff X d).mpr D)

theorem CotangentLE.generators {M : SheafOfModules.{0} X.R} {n : ℕ}
    (D : CotangentLE X d) (H : IsStein X.A) (m : Coherent X.R M) (N : BoundedBy M n) :
    ∃ s : Fin (n+d) → Sec M ⊤, Thickening.Generates M s :=
  Forster.generators H m ((charts_iff X d).mpr D) N

theorem intrinsic_iff (X : AnalyticSpace) :
    (∃ n, Nonempty (AffineModel X n)) ↔
      HolomorphicallyConvex X ∧ SeparatesPoints X ∧ ∃ d, CotangentLE X d := by
  simp only [affine_iff,charts_iff]
end Oka.Grauert.Forster
