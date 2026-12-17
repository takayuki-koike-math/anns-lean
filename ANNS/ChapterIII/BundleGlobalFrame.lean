module

public import ANNS.ChapterIII.TrivialBundleFree
public import ANNS.ChapterIII.BundleSheafIso

/-! # ANNS III.2.11–14. Triviality, a global frame, and the free section sheaf -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

def sendFrame {U : Opens X} (d : P.Iso Q) (e : P.Frame U) (h : r = s) : Q.Frame U := by
  subst s
  exact {
    basis := fun y ↦ (e.basis y).map (d.val y.val)
    sections := fun j y ↦ (d.property _).comp
      (F := fun u : U ↦ (⟨u.val,e.basis u j⟩ : TotalSpace (H r) V)) (e.sections j y) }

def Trivial : Prop := Nonempty (P.Iso (ProductBundle.bundle A r))

theorem trivial_iff_free :
    P.Trivial ↔ Nonempty (P.sheaf ≅ SheafOfModules.free (Fin r)) :=
  ⟨fun h ↦ h.map fun d ↦ P.sheafIso _ d ≪≫ example_2_14_trivial A r,
    fun h ↦ h.map fun e ↦ P.isoEquiv _ (e ≪≫ (example_2_14_trivial A r).symm)⟩

theorem trivial_iff_frame : P.Trivial ↔ Nonempty (P.Frame ⊤) := by
  constructor
  · rintro ⟨d⟩
    let T := ProductBundle.bundle A r
    exact ⟨T.sendFrame P (T.isoEquiv P (P.sheafIso T d).symm) (T.localFrame ()) rfl⟩
  · rintro ⟨e⟩
    exact P.trivial_iff_free.mpr ⟨e.free⟩

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
