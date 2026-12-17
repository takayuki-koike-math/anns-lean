module

public import ANNS.ChapterIII.ModelStalk

/-! # ANNS III.2.5. Noetherianity and unique factorization of each local ring -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

open Coherence
open scoped HolStalk

def Patch.germs (P : Patch R x) : LocalRing R x ≃+* Oka.HolGerm (H P.dim) :=
  P.stalk.trans (Holomorphic.stalkEquiv P.center)

def Modeled.germs (h : Modeled R) (p : R.space) :
    LocalRing R p ≃+* Oka.HolGerm (H (h.dimension p)) :=
  (h.patches p).germs

def ModeledAt.germs (h : ModeledAt R x n) :
    LocalRing R x ≃+* Oka.HolGerm (H n) :=
  Eq.mp (congrArg (fun k ↦ LocalRing R x ≃+* Oka.HolGerm (H k)) h.patch.choose_spec)
    h.patch.choose.germs

/-- The dimension-zero clause is a ring isomorphism with the scalars. -/
def corollary_2_5_zero (h : ModeledAt R x 0) : LocalRing R x ≃+* ℂ :=
  h.germs.trans (Weierstrass.pointEquiv _)

theorem Patch.noetherian (P : Patch R x) : IsNoetherianRing (LocalRing R x) := by
  let := theorem_1_32 P.center
  exact isNoetherianRing_of_surjective _ _ P.stalk.symm.toRingHom P.stalk.symm.surjective

theorem Patch.domain (P : Patch R x) : IsDomain (LocalRing R x) := by
  let := HolStalk.domain P.center
  exact Function.Injective.isDomain P.stalk P.stalk.injective

theorem Patch.factorial (P : Patch R x) : UniqueFactorizationMonoid (LocalRing R x) :=
  P.stalk.symm.toMulEquiv.uniqueFactorizationMonoid (theorem_1_33 P.center)

theorem corollary_2_5 (h : IsComplexManifold R) :
    CoherentRing (structureSheaf R) ∧ ∀ p : R.space,
      IsNoetherianRing (LocalRing R p) ∧ IsDomain (LocalRing R p) ∧
        UniqueFactorizationMonoid (LocalRing R p) :=
  ⟨corollary_2_5_coherent h,fun p ↦
    ⟨(h.chart.patches p).noetherian,(h.chart.patches p).domain,(h.chart.patches p).factorial⟩⟩

end ANNS.ChapterIII.ComplexGeometry
