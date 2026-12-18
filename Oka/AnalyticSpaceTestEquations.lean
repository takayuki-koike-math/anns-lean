module

public import Oka.AnalyticSpacePointIdeal

/-! Representing an arbitrary ideal of a local ring by sections and adjoining new equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {W X Y Z : AnalyticSpace}

variable {x : X} {D : Opens X}

theorem generators (J : Ideal (X.LocalRing x)) (h : x ∈ D) :
    ∃ U : Opens X, U ≤ D ∧ ∃ k : x ∈ U, ∃ (m : ℕ) (s : Fin m → Coeff X.R U),
      Nullstellensatz.generated s k = J := by
  obtain ⟨m,s,t⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian J)
  choose V _ hv a ha using fun i => StalkRing.repr (s i) h
  obtain ⟨U,e,k,l⟩ := Stein.Thickening.refine_all h hv
  refine ⟨U,e,k,m,fun i => ρ X.R (l i) (a i),?_⟩
  have q : (fun i => germ X.R k (ρ X.R (l i) (a i))) = s :=
    funext fun i => (StalkRing.restrict X.R (l i) k (a i)).trans (ha i)
  rw [Nullstellensatz.generated,q]
  exact t

theorem join {I J : Type} (a : I → Coeff X.R D) (b : J → Coeff X.R D) (h : x ∈ D) :
    Nullstellensatz.generated (Sum.elim a b) h =
      Nullstellensatz.generated a h ⊔ Nullstellensatz.generated b h := by
  unfold Nullstellensatz.generated
  rw [← Ideal.span_union]
  apply congrArg Ideal.span
  ext s
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨i,rfl⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨Sum.inl i,rfl⟩
  · exact ⟨Sum.inr i,rfl⟩
end Infinitesimal
end Oka.Grauert.AnalyticSpace
