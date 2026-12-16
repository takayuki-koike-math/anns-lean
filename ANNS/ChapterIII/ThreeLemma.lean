module

public import ANNS.ChapterIII.CoherentDefinition
public import Oka.CoherentExtensions

/-! # ANNS III.1.39. Three lemma without coherence of the base ring sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

variable {N : SheafOfModules.{0} R} {S : ShortComplex (SheafOfModules.{0} R)}

/-- The subsheaf criterion after Proposition III.1.39. -/
theorem Coherent.sub (h : Coherent N) (f : M ⟶ N) [Mono f]
    (hM : LocallyFinitelyGenerated M) : Coherent M :=
  (coherent_iff_oka M).mpr (Oka.AnalyticSheaf.coherent_of_mono R f
    (isFiniteType_of_local hM) ((coherent_iff_oka _).mp h))

theorem Coherent.of_iso (h : Coherent M) (e : M ≅ N) : Coherent N :=
  h.sub e.inv (local_of_isFiniteType (site_isFiniteType_of_iso e (isFiniteType_of_local h.1)))

theorem Coherent.kernel (h : Coherent M) (k : Coherent N) (f : M ⟶ N) :
    Coherent (Limits.kernel f) :=
  (coherent_iff_oka _).mpr (Oka.Grauert.kernel_coherent f ((coherent_iff_oka _).mp h)
    ((coherent_iff_oka _).mp k))

theorem Coherent.cokernel (k : Coherent N) (f : M ⟶ N) (h : LocallyFinitelyGenerated M) :
    Coherent (Limits.cokernel f) :=
  (coherent_iff_oka _).mpr (Oka.Grauert.cokernel_coherent f (isFiniteType_of_local h)
    ((coherent_iff_oka _).mp k))

theorem coherent_left (e : S.ShortExact) (b : Coherent S.X₂) (c : Coherent S.X₃) :
    Coherent S.X₁ :=
  (b.kernel c S.g).of_iso (IsLimit.conePointUniqueUpToIso (kernelIsKernel S.g) e.fIsKernel)

theorem coherent_middle (e : S.ShortExact) (a : Coherent S.X₁) (c : Coherent S.X₃) :
    Coherent S.X₂ :=
  (coherent_iff_oka _).mpr (Oka.Grauert.coherent_extension e ((coherent_iff_oka _).mp a)
    ((coherent_iff_oka _).mp c))

/-- In this direction finite type suffices for the subobject. -/
theorem coherent_right (e : S.ShortExact) (a : LocallyFinitelyGenerated S.X₁)
    (b : Coherent S.X₂) : Coherent S.X₃ :=
  (b.cokernel S.f a).of_iso
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel S.f) e.gIsCokernel)

theorem Coherent.biprod (a : Coherent M) (b : Coherent N) : Coherent (M ⊞ N) :=
  coherent_middle (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact a b

end ANNS.ChapterIII.Coherence

namespace ANNS.ChapterIII
open Coherence
variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}

/-- ANNS v1.2, Proposition III.1.39, p.387. -/
theorem proposition_1_39 {S : ShortComplex (SheafOfModules.{0} R)} (e : S.ShortExact) :
    (Coherent S.X₂ → Coherent S.X₃ → Coherent S.X₁) ∧
    (Coherent S.X₁ → Coherent S.X₃ → Coherent S.X₂) ∧
    (Coherent S.X₁ → Coherent S.X₂ → Coherent S.X₃) :=
  ⟨coherent_left e, coherent_middle e, fun a ↦ coherent_right e a.1⟩

end ANNS.ChapterIII
