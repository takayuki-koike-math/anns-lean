import ANNS.ChapterI.LocalDbarContinuousData

/-! A weakly holomorphic locally L2 function on an open subset of C^3
has local L2 holomorphic derivatives. Cutoffs and extension equations are
constructed by the theorem; none is an input to this example. -/

noncomputable section
open Set MeasureTheory ANNS
open scoped ContDiff

example {U V : Set (WeakWirtinger.Space 3)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : closure U ⊆ V) (hVb : Bornology.IsBounded V)
    (f : WeakWirtinger.Space 3 → ℂ) (hf : LocalLp.On f 2 volume V)
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn V f 0 j) (j : Fin 3) :
    ∃ g : WeakWirtinger.Space 3 → ℂ,MemLp g 2 (volume.restrict U) ∧
      LocalWeakWirtinger.HasDelOn U f g j :=
  LocalWeakWirtinger.lemma_I_8_39 hU hV hUV hVb hf (fun _ ↦ 0)
    (fun _ ↦ contDiffOn_const) hw j
