module

public import ANNS.ChapterIII.BumpFunctionSpace

/-! # ANNS III.2.181. Identifying sections of the unit module with holomorphic functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology

abbrev unitSheaf (a : Atlas A) : SheafOfModules.{0} (ofReduced a).R :=
  SheafOfModules.unit (ofReduced a).R

def fromSection (U : Opens X) :
    Sec (unitSheaf a) U →ₗ[ℂ] space a U where
  toFun s := ⟨⟨fun x => A.ev x s,A.cont s⟩,s,fun _ => rfl⟩
  map_add' u v := by
    apply Subtype.ext
    apply ContinuousMap.ext
    exact fun x => map_add (A.ev x) u v
  map_smul' z u := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change A.ev x ((ρ A.R (le_top (a := U)) (a.scalars z)) * (show Coeff A.R U from u)) = z * A.ev x u
    rw [map_mul,A.res,a.ev_scalars]

def sections (U : Opens X) : Sec (unitSheaf a) U ≃ₗ[ℂ] space a U :=
  LinearEquiv.ofBijective (fromSection a U) (by
    constructor
    · intro s t h
      exact A.ext (fun x => congrArg (fun f : space a U => f.val x) h)
    rintro ⟨f,s,e⟩
    exact ⟨s,Subtype.ext (ContinuousMap.ext e)⟩)

theorem section_value (s : Sec (unitSheaf a) U) (x : U) :
    (sections a U s).val x = A.ev x s := rfl

def inc (i : V ≤ U) : C(V,U) := ⟨Set.inclusion i,continuous_inclusion i⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem res_mem (i : V ≤ U) (f : space a U) : f.val.comp (inc i) ∈ space a V := by
  obtain ⟨s,e⟩ := f.property
  exact ⟨ρ A.R i s,fun x => (A.res i x s).trans (e _)⟩

def restrict (i : V ≤ U) : space a U →L[ℂ] space a V where
  toFun f := ⟨f.val.comp (inc i),res_mem a i f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((ContinuousMap.continuous_precomp (Z := ℂ) (inc i)).comp
    (continuous_subtypeVal (p := fun f => f ∈ space a U))).subtype_mk (res_mem a i)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem restrict_apply (i : V ≤ U) (f : space a U) (x : V) :
    (restrict a i f).val x = f.val (Set.inclusion i x) := rfl

theorem restrict_sections (i : V ≤ U) (s : Sec (unitSheaf a) U) :
    sections a V (rst (unitSheaf a) i s) = restrict a i (sections a U s) :=
  Subtype.ext (ContinuousMap.ext (fun x => A.res i x s))

local instance localCompact (U : Opens X) : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

def difference (U V : Opens X) : space a U × space a V →L[ℂ] space a (U ⊓ V) where
  toFun z := restrict a inf_le_left z.1 - restrict a inf_le_right z.2
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    abel
  map_smul' z x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
    exact (smul_sub z (restrict a (inf_le_left : U ⊓ V ≤ U) x.1)
      (restrict a (inf_le_right : U ⊓ V ≤ V) x.2)).symm
  cont := by
    apply continuous_induced_rng.mpr
    exact (continuous_subtypeVal.comp
      ((restrict a (inf_le_left : U ⊓ V ≤ U)).continuous.comp continuous_fst)).sub
        (continuous_subtypeVal.comp
          ((restrict a (inf_le_right : U ⊓ V ≤ V)).continuous.comp continuous_snd))

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem difference_apply (f : space a U) (g : space a V) :
    difference a U V (f,g) =
      restrict a inf_le_left f - restrict a inf_le_right g := rfl

theorem difference_sections (s : Sec (unitSheaf a) U) (t : Sec (unitSheaf a) V) :
    sections a (U ⊓ V) (diff (X := ofReduced a) (unitSheaf a) U V (s,t)) =
      difference a U V (sections a U s,sections a V t) := by
  rw [diff_apply,map_sub,restrict_sections,restrict_sections,difference_apply]

end ANNS.ChapterIII.Bumping.Runge








