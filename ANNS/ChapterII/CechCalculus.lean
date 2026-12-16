module

public import ANNS.ChapterII.CechRepresentatives

/-! # ANNS II.3.79. Coefficient morphisms, refinements and cocycles -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

abbrev A (F : AbSheaf X) (U : ι → Opens X) (n : ℕ) := C F.obj U n
abbrev Hc (F : AbSheaf X) (U : ι → Opens X) (n : ℕ) := H F.obj U n
abbrev Hs (F : AbSheaf X) (n : ℕ) := Sheaf.H.{u} F n
abbrev d (F : AbSheaf X) (U : ι → Opens X) (n : ℕ) : A F U n →ₗ[ℤ] A F U (n+1) :=
  coboundary F.obj U n

def cm (U : ι → Opens X) (f : F ⟶ G) (n : ℕ) : A F U n →ₗ[ℤ] A G U n :=
  ((coeffMap U f).f n).hom

theorem cm_apply (f : F ⟶ G) (a : A F U n) (t : Fin (n+1) → ι) :
    cm U f n a t = f.hom.app (op (meet U t)) (a t) := rfl

theorem cm_comp (f : F ⟶ G) (g : G ⟶ L) (a : A F U n) :
    cm U g n (cm U f n a) = cm U (f ≫ g) n a := rfl

theorem cm_id (a : A F U n) : cm U (𝟙 F) n a = a := rfl

theorem d_cm (f : F ⟶ G) (a : A F U n) :
    d G U n (cm U f n a) = cm U f (n+1) (d F U n a) := by
  unfold d
  rw [coboundary_eq,coboundary_eq]
  exact ConcreteCategory.congr_hom ((coeffMap U f).comm n (n+1)) a

theorem d_pull (r : Refinement U V) (a : A F U n) :
    d F V n (pull F.obj r n a) = pull F.obj r (n+1) (d F U n a) := by
  unfold d
  rw [coboundary_eq,coboundary_eq]
  exact ConcreteCategory.congr_hom ((chainMap F.obj r).comm n (n+1)) a

theorem cm_pull (r : Refinement U V) (f : F ⟶ G) (a : A F U n) :
    cm V f n (pull F.obj r n a) = pull G.obj r n (cm U f n a) :=
  (ConcreteCategory.congr_hom (congrArg (fun g : complex F.obj U ⟶ complex G.obj V ↦ g.f n) (coeff_refine f r)) a).symm

def cl (a : A F U n) (ha : d F U n a = 0) : Hc F U n :=
  cechClass (F := F) n a ha

theorem cl_surj (z : Hc F U n) : ∃ (a : A F U n) (ha : d F U n a = 0), cl a ha = z := by
  obtain ⟨a,ha,e⟩ := rep_surj (complex F.obj U) n z
  exact ⟨a,by unfold d; rw [coboundary_eq]; exact ha,e⟩

theorem cl_zero_iff (a : A F U (n+1)) (ha : d F U (n+1) a = 0) :
    cl a ha = 0 ↔ ∃ b : A F U n, d F U n b = a := by
  have hc : (complex F.obj U).d (n+1) (n+2) a = 0 := by
    unfold d at ha
    rw [coboundary_eq] at ha
    exact ha
  unfold d
  rw [coboundary_eq]
  exact rep_zero_iff (complex F.obj U) n a hc

theorem cl_sub (a b : A F U n) (ha : d F U n a = 0) (hb : d F U n b = 0) :
    cl (a-b) (by rw [map_sub,ha,hb,sub_self]) = cl a ha - cl b hb := by
  unfold d at ha hb
  rw [coboundary_eq] at ha hb
  exact rep_sub (complex F.obj U) n a b ha hb

abbrev hm (U : ι → Opens X) (f : F ⟶ G) (n : ℕ) : Hc F U n ⟶ Hc G U n :=
  homologyMap (coeffMap U f) n

theorem cl_cm (f : F ⟶ G) (a : A F U n) (ha : d F U n a = 0) :
    hm U f n (cl a ha) = cl (cm U f n a) (by rw [d_cm,ha,map_zero]) := by
  have h : d G U n (cm U f n a) = 0 := by rw [d_cm,ha,map_zero]
  unfold d at ha h
  rw [coboundary_eq] at ha h
  exact rep_map _ n (coeffMap U f) a ha h

theorem cl_pull (r : Refinement U V) (a : A F U n) (ha : d F U n a = 0) :
    onH F.obj r n (cl a ha) = cl (pull F.obj r n a) (by rw [d_pull r a,ha,map_zero]) := by
  have h : d F V n (pull F.obj r n a) = 0 := by rw [d_pull r a,ha,map_zero]
  unfold d at ha h
  rw [coboundary_eq] at ha h
  exact rep_map _ n (chainMap F.obj r) a ha h

theorem injective_zero [Injective F] (hu : iSup U = ⊤)
    (z : Hc F U (n+1)) : z = 0 := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  exact (cl_zero_iff a ha).mpr (injective_exact F hu a ha)

end Comparison

end OrderedCech

end ANNS.ChapterII
