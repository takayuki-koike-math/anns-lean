module

public import ANNS.ChapterIII.UnitStalk
public import ANNS.ChapterIII.HolomorphicStalk
public import ANNS.ChapterIII.VanishingStalk
public import Oka.IdealSheaf
public import Mathlib.RingTheory.Ideal.Maps

/-! # ANNS III.1.38. Stalk ideals of the full vanishing sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Vanishing
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf
open Coherence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Opens E} {U W : Opens Ω} {p : Ω}

open Holomorphic
open ChapterII.SheafModules
open Oka (HolGerm germAt)

abbrev vanish (Ω : Opens E) (S : Set E) :=
  idealSheaf (E := E) Ω (Subtype.val ⁻¹' S)

abbrev inc (Ω : Opens E) (S : Set E) :
    vanish Ω S ⟶ SheafOfModules.unit (sheaf Ω) :=
  kernel.ι (restrictionMorphism (E := E) Ω (Subtype.val ⁻¹' S))

abbrev toScalar (S : Set E) (p : Ω) :
    fiber (vanish Ω S) p →ₗ[ringAt (sheaf Ω) p] ringAt (sheaf Ω) p :=
  (unitStalk (sheaf Ω) p).symm.toLinearMap.comp
    (stalkMap (X := TopCat.of ↥Ω) (sheaf Ω) p (inc Ω S)).hom

theorem toScalar_injective (S : Set E) (p : Ω) : Function.Injective (toScalar S p) :=
  (unitStalk (sheaf Ω) p).symm.injective.comp
    ((mono_iff_injective_stalkMap (X := TopCat.of ↥Ω) (inc Ω S)).mp
      (inferInstanceAs (Mono (kernel.ι _))) p)

theorem toScalar_germ (S : Set E) (h : p ∈ U) (s : Sec (vanish Ω S) U) :
    toScalar S p (germ (vanish Ω S) h s) = germR (sheaf Ω) h ((inc Ω S).val.app (op U) s) :=
  (congrArg (unitStalk (sheaf Ω) p).symm
    (stalkMap_germ (X := TopCat.of ↥Ω) (sheaf Ω) p (inc Ω S) U h s)).trans
      (unitStalk_germ h _)

theorem vanishes (S : Set E) (s : Sec (vanish Ω S) U) (x : U) (hx : x.val.val ∈ S) :
    sectionValue (E := E) x ((inc Ω S).val.app (op U) s) = 0 := by
  have e := congrArg Subtype.val (idealInclusion_vanishes (E := E) Ω
    (Subtype.val ⁻¹' S) U s)
  exact congrFun (congrFun e x) ⟨hx⟩

theorem lift (S : Set E) (s : Coeff (sheaf Ω) U)
    (h : ∀ x : U, x.val.val ∈ S → sectionValue x s = 0) :
    ∃ t : Sec (vanish Ω S) U, (inc Ω S).val.app (op U) t = s := by
  apply exists_idealSection (E := E) Ω (Subtype.val ⁻¹' S) U s
  apply Subtype.ext
  funext x hx
  exact h x hx.down

variable [FiniteDimensional ℂ E]

/-- The actual stalk embedded into the analytic local ring at the point. -/
def idealAt (S : Set E) (p : Ω) : Ideal (HolGerm E) :=
  Ideal.map (stalkEquiv p).toRingHom (LinearMap.range (toScalar S p))

theorem mem_idealAt {S : Set E} {g : HolGerm E} :
    g ∈ idealAt S p ↔ ∃ t : fiber (vanish Ω S) p, stalkEquiv p (toScalar S p t) = g := by
  rw [idealAt,Ideal.mem_map_iff_of_surjective (stalkEquiv p).toRingHom (stalkEquiv p).surjective]
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,LinearMap.mem_range_self _ t,rfl⟩

theorem idealAt_bot_iff (S : Set E) (p : Ω) :
    idealAt S p = ⊥ ↔ Subsingleton (fiber (vanish Ω S) p) := by
  constructor
  · intro e
    have zero (t : fiber (vanish Ω S) p) : stalkEquiv p (toScalar S p t) = 0 := by
      have h := (mem_idealAt (S := S)).mpr ⟨t,rfl⟩
      rwa [e,Ideal.mem_bot] at h
    exact ⟨fun a b ↦ toScalar_injective S p
      ((stalkEquiv p).injective ((zero a).trans (zero b).symm))⟩
  · intro h
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨t,rfl⟩ := mem_idealAt.mp hg
    rw [h.elim t 0,map_zero,map_zero]
    exact zero_mem _

/-- A germ is in the stalk ideal precisely when some analytic representative
vanishes along S near the point. No global extension is needed. -/
theorem mem_idealAt_iff {S : Set E} {g : HolGerm E} :
    g ∈ idealAt S p ↔ ∃ (f : E → ℂ) (hf : AnalyticAt ℂ f p.val),
      germAt f p.val hf = g ∧ ∀ᶠ z in 𝓝 p.val, z ∈ S → f z = 0 := by
  constructor
  · intro hg
    obtain ⟨t,rfl⟩ := mem_idealAt.mp hg
    obtain ⟨V,_,h,s,rfl⟩ := smaller (show p ∈ (⊤ : Opens Ω) from trivial) t
    rw [toScalar_germ,stalkEquiv_germ,sectionAt_apply]
    refine ⟨_,_,rfl,?_⟩
    filter_upwards [(ambientOpen Ω V).isOpen.mem_nhds (ambientPoint h).property] with z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact fun hxS ↦ (functionOfSection_value Ω V _ ⟨x,hx⟩).trans (vanishes S s ⟨x,hx⟩ hxS)
  · rintro ⟨f,hf,rfl,e⟩
    obtain ⟨T,k,ht,hp⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and e)
    let V : Opens Ω := ⟨Subtype.val ⁻¹' T,ht.preimage continuous_subtypeVal⟩
    have ha : AnalyticOnNhd ℂ f (ambientOpen Ω V) := by
      rintro _ ⟨x,hx,rfl⟩
      exact (k hx).1
    obtain ⟨s,hs⟩ := lift S (sectionOfAnalytic Ω V f ha) (fun x hx ↦ (k x.property).2 hx)
    refine mem_idealAt.mpr ⟨germ (vanish Ω S) (show p ∈ V from hp) s,?_⟩
    rw [toScalar_germ,stalkEquiv_germ,hs,sectionAt_ofAnalytic]

end ANNS.ChapterIII.Vanishing
