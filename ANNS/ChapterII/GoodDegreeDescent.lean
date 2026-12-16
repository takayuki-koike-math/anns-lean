module

public import ANNS.ChapterII.GoodDegreeCocycle

/-! # ANNS II.3.81. The explicit change of representative on a common refinement -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.CousinData
open scoped Classical
open Topology Filter unitInterval

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

namespace DegreeOne

namespace Coordinates

def grid (U : ι → Opens X) (V : κ → Opens X) (p : ι × κ) := U p.1 ⊓ V p.2

def rows (U : ι → Opens X) (V : κ → Opens X) : Refinement U (grid U V) :=
  ⟨Prod.fst,fun _ ↦ inf_le_left⟩

def cols (U : ι → Opens X) (V : κ → Opens X) : Refinement V (grid U V) :=
  ⟨Prod.snd,fun _ ↦ inf_le_right⟩

variable {a : A (GX X G) V 1} (w : Coordinates a U) (hv : iSup V = ⊤)

def correction : A (GX X G) (grid U V) 0 := fun t ↦
  ⟨fun x ↦ w.ψ (t 0).1 (t 0).2 ⟨x.val,(x.property 0).1⟩,
    (IsLocallyConstant.iff_eventually_eq _).mpr (fun x ↦
      w.local_coord (W := meet (grid U V) t) _ _ (fun _ hy ↦ (hy 0).1) x (x.property 0).2)⟩

theorem correction_eq :
    d (GX X G) (grid U V) 0 w.correction =
      pull (GX X G).obj (rows U V) 1 (w.cochain hv) -
        pull (GX X G).obj (cols U V) 1 a := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext l; fin_cases l <;> rfl⟩
  let W := meet (grid U V) ![i,j]
  have f : W ≤ grid U V i := fun _ hx ↦ hx 0
  have g : W ≤ grid U V j := fun _ hx ↦ hx 1
  apply Subtype.ext
  funext x
  have e := congrArg (eval G x)
    (OrderedCech.delta_zero (GX X G).obj (grid U V) w.correction i j f g)
  refine e.trans ?_
  let t := (rows U V).index ∘ ![i,j]
  let v := (cols U V).index ∘ ![i,j]
  let y : meet U t := ⟨x.val,refine_le (rows U V) ![i,j] x.property⟩
  let z : meet V v := ⟨x.val,refine_le (cols U V) ![i,j] x.property⟩
  let u : U j.1 := ⟨x.val,(g x.property).1⟩
  let s : U i.1 := ⟨x.val,(f x.property).1⟩
  change w.ψ j.1 j.2 u - w.ψ i.1 i.2 s = w.diff hv t y - (a v).val z
  rw [w.diff_eq hv t y i.2 (f x.property).2,← entry_eq a v z]
  change _ = w.ψ j.1 i.2 u - w.ψ i.1 i.2 s - entry a i.2 j.2 x.val
  rw [w.change j.1 i.2 j.2 u (f x.property).2 (g x.property).2]
  change _ = entry a i.2 j.2 x.val + w.ψ j.1 j.2 u - w.ψ i.1 i.2 s - entry a i.2 j.2 x.val
  abel

theorem same_class (hu : iSup U = ⊤) (ha : d (GX X G) V 1 a = 0) :
    kappa (GX X G) 1 hu (cl (w.cochain hv) (w.closed hv)) =
      kappa (GX X G) 1 hv (cl a ha) := by
  have h : iSup (grid U V) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := covers hu x
    obtain ⟨r,hr⟩ := covers hv x
    exact Opens.mem_iSup.mpr ⟨(i,r),hi,hr⟩
  rw [← kappa_refine (rows U V) hu h,← kappa_refine (cols U V) hv h,cl_pull,cl_pull]
  exact congrArg _ ((cl_change _ _).mpr ⟨w.correction,w.correction_eq hv⟩)

end Coordinates

end DegreeOne

end ANNS.ChapterII.OrderedCech.TopologicalComparison
