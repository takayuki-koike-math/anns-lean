module

public import ANNS.ChapterII.ResolutionToInjective
public import ANNS.ChapterII.CompactMVFineSplit

/-! # ANNS II.3.74. Agreement of the cochain formula with the derived connecting morphism -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open HomologicalComplex
open MayerVietoris (signed signed_map signed_shortExact_of_pair resolution_flabby liftMap)

variable [T2Space X] {U V W : Opens X}

variable [LocallyCompactSpace X] [ParacompactSpace X] {F : SheafOfModules.{u} R}
    {K : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}

attribute [local instance] lemma_3_69

/-- No compatibility with a larger ring is required for the differentials. -/
structure FineResolution (a : F ⟶ K.X 0) : Prop where
  mono : Mono a
  first : ExactPair a (K.d 0 1)
  exact : ∀ i, K.ExactAt (i+1)
  fine : ∀ i, IsFine R (K.X i)

variable (h : FineResolution R a)

omit [T2Space X] [LocallyCompactSpace X] [ParacompactSpace X] in
include h in
theorem lift_exists : ∃ φ : K ⟶ (injectiveResolution F).cocomplex,
    a ≫ φ.f 0 = (injectiveResolution F).ι.f 0 :=
  lift_resolution h.mono h.first h.exact _

def lift (h : FineResolution R a) := (lift_exists R h).choose

include h in
theorem map_iso (U : Opens X) (n : ℕ) : IsIso (Hmap R (lift R h) U n) := by
  let T := gamma R (withinOpen U)
  let D := MayerVietoris.underlying R ⊤
  have hk : IsAcyclicResolution T K a := ⟨h.mono,h.first,h.exact,
    fun i ↦ proposition_3_70_fine R _ (enlarges U) (h.fine i)⟩
  have hi := resolution_isQuasiIso T hk (injectiveResolution F) (lift R h)
    (lift_exists R h).choose_spec
  let ψ := (T.mapHomologicalComplex _).map (lift R h)
  change IsIso (homologyMap ((D.mapHomologicalComplex _).map ψ) n)
  infer_instance

def fineIso (h : FineResolution R a) (U : Opens X) (n : ℕ) : H R K U n ≅ (groups R U n).obj F :=
  have := map_iso R h U n
  asIso (Hmap R (lift R h) U n) ≪≫ (comparison R (injectiveResolution F) U n).symm

theorem fine_boundary (hu : U ⊔ V = ⊤) (n : ℕ) :
    (fine_shortExact R K hu h.fine).δ n (n+1) rfl ≫ (fineIso R h (U ⊓ V) (n+1)).hom =
      (fineIso R h ⊤ n).hom ≫ boundary R F hu n := by
  let I := injectiveResolution F
  have eq := HomologySequence.δ_naturality (mvMap R (lift R h) U V)
    (fine_shortExact R K hu h.fine) (mv_shortExact R I.cocomplex hu (resolution_flabby R I))
    n (n+1) rfl
  simp only [fineIso,Iso.trans_hom,asIso_hom,Iso.symm_hom,boundary,
    Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc,← Category.assoc]
  exact congrArg (fun t ↦ t ≫ (comparison R I (U ⊓ V) (n+1)).inv) eq

/-- The representative in the intersection has the common differential on the two opens.
The sign is fixed by the difference of the two extensions on the preceding arrow. -/
theorem boundary_representative (hu : U ⊔ V = ⊤) (i : ℕ)
    (c : (onOpen R K ⊤).X i) (hc : (onOpen R K ⊤).d i (i+1) c = 0)
    (b : (mv R K U V).X₂.X i) (hb : (mv R K U V).g.f i b = c) :
    ∃ (z : (onOpen R K (U ⊓ V)).X (i+1)) (hz : (onOpen R K (U ⊓ V)).d (i+1) (i+2) z = 0),
      (mv R K U V).f.f (i+1) z = (mv R K U V).X₂.d i (i+1) b ∧
      boundary R F hu i ((fineIso R h ⊤ i).hom (MayerVietoris.cocycleClass _ i c hc)) =
        (fineIso R h (U ⊓ V) (i+1)).hom (MayerVietoris.cocycleClass _ (i+1) z hz) := by
  obtain ⟨z,hz,he,hd⟩ := connecting_formula R K hu h.fine i c hc b hb
  refine ⟨z,hz,he,?_⟩
  rw [← AddCommGrpCat.comp_apply,← fine_boundary R h hu i,AddCommGrpCat.comp_apply]
  exact congrArg (fun t : H R K (U ⊓ V) (i+1) ↦ (fineIso R h (U ⊓ V) (i+1)).hom t) hd

end CompactMV

end SheafModules

end ANNS.ChapterII
