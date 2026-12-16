module

public import ANNS.ChapterII.SheafModuleCriteria
public import Oka.SiteSections

/-! # ANNS III.1.36. Uniform local generation by a finite family of sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence

/-- A sheaf of rings as in ANNS II.3.58. Commutativity is unnecessary here. -/
abbrev RingSheaf (Y : Type) [TopologicalSpace Y] := TopCat.Sheaf RingCat.{0} (TopCat.of Y)

open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

abbrev Coeff (R : RingSheaf X) (U : Opens X) := ↥(R.obj.obj (op U))
abbrev Sec (M : SheafOfModules.{0} R) (U : Opens X) := ↥(M.val.obj (op U))
abbrev ringAt (R : RingSheaf X) (x : X) :=
  ↥(TopCat.Presheaf.stalk (X := TopCat.of X) R.obj x)
abbrev fiber (M : SheafOfModules.{0} R) (x : X) :=
  ↥(stalkObj (X := TopCat.of X) R x M)

abbrev germR (R : RingSheaf X) (h : x ∈ U) : Coeff R U →+* ringAt R x :=
  (TopCat.Presheaf.germ (X := TopCat.of X) R.obj U x h).hom

abbrev germ (M : SheafOfModules.{0} R) (h : x ∈ U) : Sec M U →+ fiber M x :=
  (TopCat.Presheaf.germ (X := TopCat.of X) M.val.presheaf U x h).hom

abbrev cut (M : SheafOfModules.{0} R) (i : W ≤ U) (s : Sec M U) : Sec M W :=
  res M (homOfLE i) s

theorem germ_cut (i : W ≤ U) (h : x ∈ W) (s : Sec M U) :
    germ M h (cut M i s) = germ M (i h) s :=
  TopCat.Presheaf.germ_res_apply (X := TopCat.of X) M.val.presheaf (homOfLE i) x h s

theorem germ_act (h : x ∈ U) (a : Coeff R U) (s : Sec M U) :
    germ M h (a • s) = germR R h a • germ M h s :=
  germ_hom_smul (X := TopCat.of X) R x M.val U h a s

theorem smaller (h : x ∈ U) (z : fiber M x) :
    ∃ V : Opens X, ∃ (_ : V ≤ U) (k : x ∈ V) (s : Sec M V), germ M k s = z :=
  by
    obtain ⟨V, i, k, s, e⟩ := TopCat.Presheaf.exists_le_germ_eq (C := AddCommGrpCat.{0})
      (X := TopCat.of X) M.val.presheaf (x := x) z h
    exact ⟨V, i, k, s, e⟩

/-- Simultaneous representatives, including the empty family. -/
theorem coefficient_representatives [Finite I] (h : x ∈ U) (a : I → ringAt R x) :
    ∃ V : Opens X, ∃ (_ : V ≤ U) (k : x ∈ V) (b : I → Coeff R V),
      ∀ i, germR R k (b i) = a i := by
  choose D hd b hb using fun i ↦
    TopCat.Presheaf.exists_germ_eq (X := TopCat.of X) R.obj (a i)
  let V : Opens X := ⟨(U : Set X) ∩ ⋂ i, (D i : Set X),
    U.isOpen.inter (isOpen_iInter_of_finite fun i ↦ (D i).isOpen)⟩
  have hV : x ∈ V := ⟨h,Set.mem_iInter.mpr hd⟩
  have j (i : I) : V ≤ D i := fun _ hw ↦ Set.mem_iInter.mp hw.2 i
  refine ⟨V,fun _ hw ↦ hw.1,hV,fun i ↦ R.obj.map (homOfLE (j i)).op (b i),fun i ↦ ?_⟩
  exact (TopCat.Presheaf.germ_res_apply (X := TopCat.of X) R.obj
    (homOfLE (j i)) x hV (b i)).trans (hb i)

def Spans (M : SheafOfModules.{0} R) (s : I → Sec M U) : Prop :=
  ∀ (x : X) (h : x ∈ U), Submodule.span (ringAt R x)
    (Set.range fun i ↦ germ M h (s i)) = ⊤

/-- ANNS III.1.36, first sentence. A single neighbourhood and a single finite
tuple have to work at every point of that neighbourhood. -/
def LocallyFinitelyGenerated (M : SheafOfModules.{0} R) : Prop :=
  ∀ p : X, ∃ (U : Opens X), p ∈ U ∧ ∃ (r : ℕ) (s : Fin r → Sec M U), Spans M s

theorem spans_iff [Fintype I] (s : I → Sec M U) :
    Spans M s ↔ ∀ (x : X) (h : x ∈ U) (z : fiber M x),
      ∃ a : I → ringAt R x, ∑ i, a i • germ M h (s i) = z := by
  unfold Spans
  simp only [Submodule.eq_top_iff', Submodule.mem_span_range_iff_exists_fun]

theorem of_finite_family [Finite I] (s : I → Sec M U) (h : Spans M s) :
    ∃ (r : ℕ) (t : Fin r → Sec M U), Spans M t := by
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  refine ⟨_,s ∘ e,fun y hy ↦ ?_⟩
  have eq : Set.range (fun i ↦ germ M hy ((s ∘ e) i)) =
      Set.range (fun i ↦ germ M hy (s i)) :=
    by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨e i,rfl⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨j,rfl⟩ := e.surjective i
        exact ⟨j,rfl⟩
  rw [eq]
  exact h y hy

end ANNS.ChapterIII.Coherence
