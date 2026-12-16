module

public import ANNS.ChapterII.InternalHomRead
public import ANNS.ChapterII.InternalHomFunctor
public import ANNS.ChapterII.SheafModuleCriteria

/-! # ANNS II.3.103, II.3.108. A sheaf epimorphism postcomposed with Hom from a finite locally free source is an epimorphism. -/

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

open Twist.LocalCoordinates
variable {I : Type u}

open SheafModules

theorem finite_lift [Finite I] (q : N ⟶ P) [Epi q] (s : I → sec P V)
    (x : X) (hx : x ∈ V) :
    ∃ (D : Opens X) (k : D ≤ V) (a : I → sec N D),
      x ∈ D ∧ ∀ i, q.val.app (op D) (a i) = resM k (s i) := by
  choose W l b hw hb using fun i ↦ local_lift_of_epi _ q V (s i) x hx
  let k (i : I) : V ⊓ iInf W ≤ W i := inf_le_right.trans (iInf_le W i)
  refine ⟨_,inf_le_left,fun i ↦ resM (k i) (b i),⟨hx,common W hw⟩,?_⟩
  intro i
  refine (PresheafOfModules.naturality_apply q.val (homOfLE (k i)).op (b i)).trans ?_
  rw [hb]
  exact res_comp (k i) (l i) (s i)

theorem chart_lift [Fintype I] (e : Chart M U I) (h : V ≤ U)
    (q : N ⟶ P) [Epi q] (f : sections M P V) (x : X) (hx : x ∈ V) :
    ∃ (D : Opens X) (k : D ≤ V) (g : sections M N D),
      x ∈ D ∧ postMap M q D g = restrict k f := by
  obtain ⟨D,k,a,hd,ha⟩ := finite_lift q (e.read h P f) x hx
  refine ⟨D,k,(e.read (k.trans h) N).symm a,hd,?_⟩
  apply (e.read (k.trans h) P).injective
  funext i
  rw [e.read_res h k f i]
  change q.val.app (op D) (e.read (k.trans h) N ((e.read (k.trans h) N).symm a) i) = _
  rw [LinearEquiv.apply_symm_apply,ha]

theorem post_epi (h : IsFramed M) (q : N ⟶ P) [Epi q] : Epi (post M q) := by
  apply (epi_iff_local_lifting _ _).mpr
  intro V f x hx
  obtain ⟨U,hu,I,hI,⟨e⟩⟩ := h x
  let := Fintype.ofFinite I
  obtain ⟨D,k,a,hd,ha⟩ := chart_lift e (inf_le_right : V ⊓ U ≤ U) q (restrict inf_le_left f)
    x ⟨hx,hu⟩
  exact ⟨D,k.trans inf_le_left,⟨a,ha⟩,hd⟩

theorem post_epi_finite (h : FiniteLocallyFree M) (q : N ⟶ P) [Epi q] : Epi (post M q) :=
  post_epi (framed h) q

end ANNS.ChapterII.Ringed.InternalHom
