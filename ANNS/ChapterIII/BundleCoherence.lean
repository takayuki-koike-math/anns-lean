module

public import ANNS.ChapterIII.LocallyFreeCoherence
public import ANNS.ChapterIII.ManifoldCoherence
public import ANNS.ChapterIII.BundleRecovery

/-! # ANNS III.2.16. Coherence of locally free sheaves and the three sheaves attached to a morphism -/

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

open Coherence

variable {R : LocRingSpC} {M N : Modules.Mod R.space.toRingedSpace}

theorem corollary_2_16 (h : IsComplexManifold R) (hm : Modules.FiniteLocallyFree M) :
    Coherent M := coherent_of_finite_locally_free (corollary_2_5_coherent h) hm

theorem coherent_sequence (hr : IsComplexManifold R)
    (hm : Modules.FiniteLocallyFree M) (hn : Modules.FiniteLocallyFree N) (f : M ⟶ N) :
    Coherent (kernel f) ∧ Coherent (Abelian.image f) ∧ Coherent (cokernel f) := by
  have a := corollary_2_16 hr hm
  have b := corollary_2_16 hr hn
  exact ⟨a.kernel b f,a.image b f,b.cokernel f a.1⟩

namespace HolBundle

variable {A : Atlas X} {r s : ℕ} {V : X → Type} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (Bundle.TotalSpace (H r) V)]

theorem Presentation.coherent (P : Presentation A V r) : Coherent P.sheaf :=
  coherent_of_finite_locally_free (S := InternalHom.space A.functions)
    A.coherent P.finite_locally_free

theorem Object.coherent (P : Object A r) : Coherent P.sheaf := P.data.coherent

theorem Object.maps (P : Object A r) (Q : Object A s) (f : P.sheaf ⟶ Q.sheaf) :
    Coherent (kernel f) ∧ Coherent (Abelian.image f) ∧ Coherent (cokernel f) :=
  ⟨P.coherent.kernel Q.coherent f,P.coherent.image Q.coherent f,
    Q.coherent.cokernel f P.coherent.1⟩

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
