module

public import ANNS.ChapterIII.ComplexLineAtlas

/-! # ANNS III.2.2. The given structure sheaf and evaluation of pullbacks -/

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

namespace Modeled

variable (h : Modeled R)

/-- The ring structure on each open is the usual function ring structure. -/
def sections (U : Opens R.space) : Sections R.space U ≃+* h.atlas.Ring U :=
  RingEquiv.ofBijective _ (Reconstruction.asFunction_bijective h.patches U)

theorem sections_value (U : Opens R.space) (s : Sections R.space U) (z : U) :
    (h.sections U s).val z = R.value z s := rfl

theorem section_restrict {U W : Opens R.space} (i : U ⟶ W) (s : Sections R.space W) :
    h.sections U (R.space.presheaf.map i.op s) =
      h.atlas.functions.restrict i (h.sections W s) :=
  Subtype.ext (funext fun z ↦ value_res i.le s z)

def functions : Sections R.space ⊤ ≃ {g : R.space → ℂ // h.atlas.Regular line g} :=
  (h.sections ⊤).toEquiv.trans (globalSections h.atlas)

theorem functions_apply (s : Sections R.space ⊤) (z : R.space) :
    (h.functions s).val z = R.value (U := ⊤) ⟨z,trivial⟩ s := rfl

theorem sharp (k : Modeled S) (f : R ⟶ S) (V : Opens S.space) (s : Sections S.space V)
    (z : (Opens.map f.val.base).obj V) :
    (h.sections _ (f.val.c.app (op V) s)).val z =
      (k.sections V s).val ⟨f.val.base z.val,z.property⟩ :=
  remark_3_95 f (V := V) z s

theorem functions_pull (k : Modeled S) (f : R ⟶ S) (s : Sections S.space ⊤) :
    (h.functions (f.val.c.app (op ⊤) s)).val = (k.functions s).val ∘ f.val.base :=
  funext fun z ↦ h.sharp k f ⊤ s ⟨z,trivial⟩

end Modeled

end ANNS.ChapterIII.ComplexGeometry
