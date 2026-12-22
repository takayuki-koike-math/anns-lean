module

public import ANNS.ChapterIII.CechDescentPull

/-! # ANNS III.2.161, (218). Global representatives after shrinking -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.CechLadder

open ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.CechSign
open HomologicalComplex
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {X : TopCat.{0}} {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    {K : CochainComplex (SheafOfModules.{0} R) ℕ}
    {i n j : ℕ}


def Shrinks (r : Refinement U V) : Prop :=
  ∀ k, closure (V k : Set X) ⊆ U (r.index k)

variable (r : Refinement U V)

theorem Shrinks.all {r : Refinement U V} (hr : Shrinks r) (t : Fin (n+1) → κ) :
    closure (meet V t : Set X) ⊆ meet U (r.index ∘ t) :=
  fun _ hx a => hr _ (closure_mono (show (meet V t : Set X) ⊆ V (t a)
    from fun _ h => h a) hx)

theorem soft_lift (M : SheafOfModules.{0} R) (h : SheafModules.IsSoft R M)
    (W T : Opens X) (a : W ≤ T) (b : closure (W : Set X) ⊆ T)
    (s : S (ab M).obj T) :
    ∃ y : (Γ R).obj M, res (ab M).obj (le_top : W ≤ ⊤) y = res (ab M).obj a s := by
  obtain ⟨y,Z,hz,f,hf⟩ := h _ isClosed_closure T b s
  have i : W ≤ Z := Set.Subset.trans subset_closure hz
  refine ⟨y,?_⟩
  exact (res_res (ab M).obj i le_top y).symm.trans
    ((congrArg (res (ab M).obj i) hf.symm).trans (res_res (ab M).obj i f.le s))

abbrev Global (K : CochainComplex (SheafOfModules.{0} R) ℕ) (κ : Type) :=
  ∀ i n : ℕ, (Fin (n+1) → κ) → (Γ R).obj (K.X i)

def localize (V : κ → Opens X) (B : Global K κ) : ArrayOf K V :=
  fun i n t => res (ab (K.X i)).obj le_top (B i n t)

theorem simultaneous (h : ∀ i, SheafModules.IsSoft R (K.X i))
    (hr : Shrinks r) (B : ArrayOf K U) :
    ∃ Y : Global K κ, localize V Y = refineArray r B := by
  choose y hy using fun i n (t : Fin (n+1) → κ) =>
    soft_lift (K.X i) (h i) _ _ (refine_le r t) (hr.all t) (B i n (r.index ∘ t))
  exact ⟨y,funext fun i => funext fun n => funext (hy i n)⟩

end ANNS.ChapterIII.CechLadder
