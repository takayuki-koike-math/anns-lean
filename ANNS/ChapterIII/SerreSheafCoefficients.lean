module

public import ANNS.ChapterIII.SerreSheafTopology
public import ANNS.ChapterIII.OmegaDolbeault
public import ANNS.ChapterIII.SectionDolbeault
public import ANNS.ChapterIII.DualSheaf
public import ANNS.ChapterII.InternalHomDualMap

/-! # ANNS III.2.121. Identification of Ωⁿ ⊗ Hom(F, 𝒪) with the holomorphic dual-bundle model -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

variable {M N : Coefficients A} (b : A.Pure n)
variable {E : Object A r} (e : M ≅ E.sheaf)

abbrev twist (b : A.Pure n) (M : Coefficients A) : Coefficients A :=
  (Modules.tensor (InternalHom.dual M)).obj (Tangent.omega b n)

def dualSheaf : InternalHom.dual M ≅ (Dual.bundle E.data).sheaf :=
  ((InternalHom.dualFunctor _).mapIso e.op).symm ≪≫ (Dual.iso E.data).symm

def twistSheaf : twist b M ≅ Tangent.omegaWith b n (Dual.bundle E.data) :=
  (RankDescent.tensorSecond (Tangent.omega b n)).mapIso (dualSheaf e) ≪≫
    Tangent.omegaTensor b n (Dual.bundle E.data)

variable [T2Space X] [CompactSpace X]

def ordinary (q : ℕ) : Dol E.data 0 q ≃ₗ[ℂ] Group A M q :=
  comparison b (E := E) (F := E) E.data.functionEncoding e q

def twisted (q : ℕ) :
    Dol (Dual.bundle E.data).data n q ≃ₗ[ℂ] Group A (twist b M) q :=
  comparison b (E := Dual.bundle E.data) (F := Tangent.valued b n (Dual.bundle E.data))
    (Tangent.omegaEncoding b n (Dual.bundle E.data)) (twistSheaf b e) q

include b e in
theorem finite_pair (q l : ℕ) :
    FiniteDimensional ℂ (Group A M q) ∧ FiniteDimensional ℂ (Group A (twist b M) l) :=
  ⟨comparison_finite b (E := E) (F := E) E.data.functionEncoding e q,
    comparison_finite b (E := Dual.bundle E.data) (F := Tangent.valued b n (Dual.bundle E.data))
      (Tangent.omegaEncoding b n (Dual.bundle E.data)) (twistSheaf b e) l⟩

end Serre

end ANNS.ChapterIII.ComplexGeometry
