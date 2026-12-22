module

public import ANNS.ChapterIII.FlatLineMaximum
public import ANNS.ChapterIII.LocalDivision

/-! # ANNS III.2.197. A nowhere-zero section gives an actual isomorphism with the structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology
open Descent Descent.Frame Potentials Plurisubharmonic Plurisubharmonic.Space Plurisubharmonic.Poles
variable {X : LocRingSpC} {U V W : Opens X.space} {M : Modules.Mod X.space.toRingedSpace}
variable (b : Framing M)

open QuotientCoherence (germAt)
open LocalEquation (local_division cut_cut)

abbrev structureLine (X : LocRingSpC) : Modules.Mod X.space.toRingedSpace :=
  SheafOfModules.unit (Modules.ring X.space.toRingedSpace)

def multiply (s : H0 M) (P : X.space → Opens X.space) :
    LocalMap (structureLine X) M P where
  map _ {T} _ :=
    (LinearMap.id : R X.space.toRingedSpace T →ₗ[R X.space.toRingedSpace T]
      R X.space.toRingedSpace T).smulRight (resM (le_top : T ≤ ⊤) s)
  natural := by
    intro i D T h k a
    let z : R X.space.toRingedSpace T := a
    exact (res_smul k z (resM (le_top : T ≤ ⊤) s)).trans
      (congrArg (fun t : sec M D => resR k z • t) (res_comp k le_top s))
  agree := by intros; rfl

theorem local_unit (s : H0 M) (i : b.I) (p : b.family i)
    (hp : X.value p (localValue b s i) ≠ 0) :
    ∃ (W : Opens X.space) (l : W ≤ b.family i), p.val ∈ W ∧
      IsUnit (LocalEquation.cut l (localValue b s i)) := by
  have ha : IsUnit (germAt X p.property (localValue b s i)) := by
    by_contra h
    exact hp ((X.value_eq_zero p _).mpr h)
  obtain ⟨W,l,j,hw,hd⟩ := local_division p.property p.property
    (ha.dvd : germAt X p.property (localValue b s i) ∣ germAt X p.property
      (1 : Sections X.space (b.family i)))
  rw [map_one] at hd
  exact ⟨W,l,hw,isUnit_of_dvd_one hd⟩

theorem frame_bijective (e : Frame M U) (l : V ≤ U) (t : sec M V)
    (ht : IsUnit (val e l t)) :
    Function.Bijective (fun z : R X.space.toRingedSpace V => z • t) := by
  have j : Function.Injective (val e l) := Function.LeftInverse.injective (vec_val e l)
  constructor
  · intro a c h
    have q := congrArg (val e l) h
    change val e l (a • t) = val e l (c • t) at q
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at q
    exact ht.mul_right_cancel q
  intro y
  obtain ⟨a,ha⟩ := (ht.dvd : val e l t ∣ val e l y)
  refine ⟨a,j ?_⟩
  rw [map_smul,smul_eq_mul,mul_comm,← ha]

theorem trivialize {s : H0 M} (h : ∀ i (p : b.family i), X.value p (localValue b s i) ≠ 0) :
    Nonempty (structureLine X ≅ M) := by
  have ex (p : X.space) : ∃ (W : Opens X.space), p ∈ W ∧ ∃ (i : b.I) (l : W ≤ b.family i),
      IsUnit (LocalEquation.cut l (localValue b s i)) := by
    obtain ⟨i,hi⟩ := covers b p
    obtain ⟨W,l,hw,hu⟩ := local_unit b s i ⟨p,hi⟩ (h i _)
    exact ⟨W,hw,i,l,hu⟩
  choose P hp u using ex
  have total : iSup P = ⊤ := top_unique (fun p _ => Opens.mem_iSup.mpr ⟨p,hp p⟩)
  refine ⟨(multiply s P).iso total ?_⟩
  intro p T k
  obtain ⟨i,l,hu⟩ := u p
  apply frame_bijective (b.frame i) (k.trans l) (resM le_top s)
  rw [← restrict_local]
  have he := hu.map (LocalEquation.cut k)
  rw [cut_cut] at he
  exact he

abbrev cl : Pic X.space.toRingedSpace :=
  lineClass M (Framing.frames_iff.mp ⟨b⟩)

theorem class_zero : cl b = 0 ↔ Nonempty (structureLine X ≅ M) := by
  rw [eq_comm,← unit_class X.space.toRingedSpace,cl,class_eq_iff]

theorem trivial_of_section [CompactSpace X.space] [ConnectedSpace X.space]
    (h : IsComplexSpace X) (r : Reduced X) (d : Unitary b)
    {s : H0 M} (hs : s ≠ 0) : cl b = 0 :=
  (class_zero b).mpr (trivialize b (no_zeros b h r d hs))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

