module

public import ANNS.ChapterIII.ClosedFactorization

/-! # ANNS III.2.28. The closed subspace represents maps killing the given ideal -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace DefiningIdeal

variable (J : DefiningIdeal R)

theorem presentation : ClosedEmbedding.Presentation J.inclusionMap :=
  ⟨J.inclusion_closed,J.local_lifts⟩

instance : Mono J.inclusionMap := J.presentation.mono

def Vanishes (u : T ⟶ R) : Prop :=
  ∀ (U : Opens R.space) (s : Sections R.space U), s ∈ J.onOpen U → u.val.c.app (op U) s = 0

theorem kills_iff (u : T ⟶ R) :
    ClosedEmbedding.Kills J.inclusionMap u ↔ J.Vanishes u :=
  ⟨fun h U s hs ↦ h U s ((J.kernel_iff s).mpr hs),
    fun h U s hs ↦ h U s ((J.kernel_iff s).mp hs)⟩

theorem universal (u : T ⟶ R) :
    J.Vanishes u ↔ ∃! g : T ⟶ J.object, g ≫ J.inclusionMap = u := by
  refine ⟨fun h ↦ J.presentation.factor ((J.kills_iff u).mpr h),?_⟩
  rintro ⟨g,rfl,_⟩
  exact (J.kills_iff _).mp (ClosedEmbedding.kills_comp g)

def lift (u : T ⟶ R) (h : J.Vanishes u) : T ⟶ J.object :=
  ClosedEmbedding.lift J.presentation ((J.kills_iff _).mpr h)

theorem lift_comp (u : T ⟶ R) (h : J.Vanishes u) : J.lift u h ≫ J.inclusionMap = u :=
  ClosedEmbedding.lift_comp J.presentation ((J.kills_iff _).mpr h)

theorem lift_base (u : T ⟶ R) (h : J.Vanishes u) (x : T.space) :
    J.j ((J.lift u h).val.base x) = u.val.base x :=
  congrArg (fun w : T ⟶ R ↦ w.val.base x) (J.lift_comp u h)

theorem lift_scalar (u : T ⟶ R) (h : J.Vanishes u) (c : ℂ) :
    (J.lift u h).val.c.app (op ⊤) (J.scalar c) = T.scalar c := (J.lift u h).property c

def identify {u : T ⟶ R} (hu : ClosedEmbedding.Presentation u)
    (h : ∀ (U : Opens R.space) (s : Sections R.space U), u.val.c.app (op U) s = 0 ↔
      s ∈ J.onOpen U) : T ≅ J.object :=
  ClosedEmbedding.compare J.presentation hu
    ((J.kills_iff u).mpr (fun U s ↦ (h U s).mpr))
    (fun U s hs ↦ (J.kernel_iff s).mpr ((h U s).mp hs))

theorem identify_comp {u : T ⟶ R} (hu : ClosedEmbedding.Presentation u)
    (h : ∀ (U : Opens R.space) (s : Sections R.space U), u.val.c.app (op U) s = 0 ↔
      s ∈ J.onOpen U) : (J.identify hu h).hom ≫ J.inclusionMap = u :=
  ClosedEmbedding.compare_comp _ _ _ _

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
