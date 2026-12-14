module

public import ANNS.ChapterI.LocalDbarCutoff
public import ANNS.ChapterI.CompactSchwartzCutoffs

/-! # I.8.39: H1 representatives from genuinely local d-bar data

Only local L2 integrability and local weak test identities are supplied.
Compact neighborhoods and smooth cutoffs are constructed, and their extension
equations are proved. The conclusion is a global H1 representative agreeing
on any relatively compact measurable subset of the open domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem exists_h1_on {n : ℕ} {Ω U : Set (Space n)}
    (hΩ : IsOpen Ω) (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω) {f : Space n → F}
    (hf : LocalLp.On f 2 volume Ω) (g : Fin n → Space n → F)
    (hg : ∀ j,LocalLp.On (g j) 2 volume Ω) (hw : ∀ j,HasDbarOn Ω f (g j) j) :
    ∃ u : Lp F 2 (volume : Measure (Space n)),
      MemSobolev 1 2 (Lp.toTemperedDistributionCLM F volume 2 u) ∧
        (u : Space n → F)=ᵐ[volume.restrict U] f := by
  obtain ⟨L,hL,hKL,hLΩ⟩ := exists_compact_between hK hΩ hUΩ
  obtain ⟨a,ha,hs,h1⟩ := CompactSchwartzCutoffs.exists_cutoff hK isOpen_interior hKL
  exact local_h1_representative hL.measurableSet hU
    (subset_closure.trans (hKL.trans interior_subset))
    (hf.memLp_compact hLΩ hL) g
    (fun j ↦ (hg j).memLp_compact hLΩ hL)
    (fun j ↦ (hw j).mono hLΩ) a ha (hs.trans interior_subset)
    (fun x hx ↦ h1.self_of_nhdsSet x (subset_closure hx))

end ANNS.LocalWeakWirtinger
