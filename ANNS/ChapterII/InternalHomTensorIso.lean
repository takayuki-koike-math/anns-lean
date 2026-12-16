module

public import ANNS.ChapterII.InternalHomCover
public import ANNS.ChapterII.InternalHomTensorChart
public import ANNS.ChapterII.InternalHomTensorMap

/-! # ANNS II.3.103, II.3.108. The tensor description as an isomorphism of functors and exactness for finite locally free source. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

open scoped TensorProduct
open MonoidalCategory

theorem pairing_local (h : IsFramed M) (N : Modules.Mod X) :
    IsIso ((sheafify X).map (preTensor M N)) := by
  obtain ⟨B,hb,c⟩ := cover h
  apply local_iso (preTensor M N) hb
  intro x V k
  obtain ⟨I,hI,⟨e⟩⟩ := c x
  let := Fintype.ofFinite I
  exact e.pairing_bijective k N

theorem pairing_isIso (h : IsFramed M) : IsIso (pairing M) := by
  have (N : Modules.Mod X) : IsIso ((pairing M).app N) := by
    have := pairing_local h N
    change IsIso ((sheafify X).map (preTensor M N) ≫ (Twist.adj X).counit.app _)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

def tensorIso (h : IsFramed M) : Modules.tensor (dual M) ≅ functor M :=
  letI := pairing_isIso h
  asIso (pairing M)

theorem dual_flat (h : IsFramed M) : Modules.Flat (dual M) := flat (dual_framed h)

theorem exact_of_framed (h : IsFramed M) : ExactFunctor (functor M) := by
  have hl := (dual_flat h).1
  have hr := (dual_flat h).2
  exact ⟨preservesFiniteLimits_of_natIso (tensorIso h),
    preservesFiniteColimits_of_natIso (tensorIso h)⟩

def proposition_3_108_tensor (h : FiniteLocallyFree M) :
    Modules.tensor (dual M) ≅ functor M := tensorIso (framed h)

theorem proposition_3_108_exact (h : FiniteLocallyFree M) :
    ExactFunctor (functor M) := exact_of_framed (framed h)

theorem post_exact (h : IsFramed M) {S : ShortComplex (Modules.Mod X)} (hs : S.ShortExact) :
    (S.map (functor M)).ShortExact := by
  obtain ⟨e,m,p⟩ := (definition_3_38 _).mp (exact_of_framed h) S hs
  have : Mono (S.map (functor M)).f := m
  have : Epi (S.map (functor M)).g := p
  exact ShortComplex.ShortExact.mk e.2

end ANNS.ChapterII.Ringed.InternalHom
