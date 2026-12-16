module

public import ANNS.ChapterIII.HolomorphicSections
public import Oka.StalkModel

/-! # ANNS III.1.35–42. The structure sheaf stalk and the ring of convergent germs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Holomorphic
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf
open Coherence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Opens E} {U W : Opens Ω} {p : Ω}

open Oka (HolGerm germAt germAt_congr germAt_eq_iff)

theorem repr_agrees (x : Ω) (f : Hol Ω) {g : E → ℂ} (h : ∀ z : Ω, g z = f.val z) :
    repr f =ᶠ[𝓝 x.val] g := by
  filter_upwards [Ω.isOpen.mem_nhds x.property] with z hz
  exact (value f ⟨z,hz⟩).trans (h ⟨z,hz⟩).symm

/-- Take a function germ and translate its center to the origin. -/
def atPoint (x : Ω) : Hol Ω →+* HolGerm E where
  toFun f := germAt (repr f) x (analytic f x x.property)
  map_zero' := germAt_congr _ (analyticAt_const (v := (0 : ℂ)))
    (repr_agrees x 0 fun _ ↦ rfl)
  map_one' := germAt_congr _ (analyticAt_const (v := (1 : ℂ)))
    (repr_agrees x 1 fun _ ↦ rfl)
  map_add' f g := germAt_congr _ ((analytic f x x.property).add (analytic g x x.property))
    (repr_agrees x _ (fun z ↦ congrArg₂ (· + ·) (value f z) (value g z)))
  map_mul' f g := germAt_congr _ ((analytic f x x.property).mul (analytic g x x.property))
    (repr_agrees x _ (fun z ↦ congrArg₂ (· * ·) (value f z) (value g z)))

theorem atPoint_apply (x : Ω) (f : Hol Ω) :
    atPoint x f = germAt (repr f) x (analytic f x x.property) := rfl

theorem atPoint_value (x : Ω) (f : Hol Ω) :
    Oka.HolGerm.value (atPoint x f) = f.val x :=
  (Oka.germAt_value _ _ (analytic f x x.property)).trans (value f x)

theorem atPoint_ofAnalytic (x : Ω) (f : E → ℂ) (hf : AnalyticOnNhd ℂ f Ω) :
    atPoint x (ofAnalytic f hf) = germAt f x (hf x x.property) :=
  germAt_congr (analytic (ofAnalytic f hf) x x.property) (hf x x.property)
    (repr_agrees x _ fun _ ↦ rfl)

variable [FiniteDimensional ℂ E]

abbrev ambientPoint (h : p ∈ U) : ambientOpen Ω U := ⟨p.val,p,h,rfl⟩

def sectionAt (h : p ∈ U) : Coeff (sheaf Ω) U →+* HolGerm E :=
  (atPoint (ambientPoint h)).comp (sections Ω U).toRingHom

theorem sectionAt_apply (h : p ∈ U) (s : Coeff (sheaf Ω) U) :
    sectionAt h s = germAt (functionOfSection Ω U s) p
      (functionOfSection_analytic Ω U s _ (ambientPoint h).property) :=
  atPoint_ofAnalytic (ambientPoint h) _ _

theorem sectionAt_ofAnalytic (h : p ∈ U) (g : E → ℂ)
    (hg : AnalyticOnNhd ℂ g (ambientOpen Ω U)) :
    sectionAt h (sectionOfAnalytic Ω U g hg) = germAt g p (hg _ (ambientPoint h).property) := by
  rw [sectionAt_apply]
  apply germAt_congr
  filter_upwards [(ambientOpen Ω U).isOpen.mem_nhds (ambientPoint h).property] with z hz
  exact functionOfSection_sectionOfAnalytic Ω U g hg hz

theorem sectionAt_restrict (i : W ≤ U) (h : p ∈ W) (s : Coeff (sheaf Ω) U) :
    sectionAt h (Oka.Transfer.ρ (sheaf Ω) i s) = sectionAt (i h) s := by
  rw [sectionAt_apply,sectionAt_apply]
  apply germAt_congr
  filter_upwards [(ambientOpen Ω W).isOpen.mem_nhds (ambientPoint h).property] with z hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact sections_restrict s i ⟨x,hx⟩

theorem sectionAt_local_eq (h : p ∈ U) (s t : Coeff (sheaf Ω) U)
    (e : sectionAt h s = sectionAt h t) :
    ∃ (W : Opens Ω) (_ : p ∈ W) (i : W ⟶ U),
      (sheaf Ω).obj.map i.op s = (sheaf Ω).obj.map i.op t := by
  rw [sectionAt_apply,sectionAt_apply,germAt_eq_iff] at e
  obtain ⟨T,k,ht,hm⟩ := mem_nhds_iff.mp e
  let W : Opens Ω := U ⊓ ⟨Subtype.val ⁻¹' T,ht.preimage continuous_subtypeVal⟩
  have i : W ≤ U := inf_le_left
  refine ⟨W,⟨h,hm⟩,homOfLE i,section_ext_value _ _ fun x ↦ ?_⟩
  rw [sectionValue_res,sectionValue_res]
  rw [← functionOfSection_value,← functionOfSection_value]
  exact k x.property.2

theorem realize_germ (p : Ω) (b : HolGerm E) :
    ∃ (U : Opens Ω) (h : p ∈ U) (s : Coeff (sheaf Ω) U), sectionAt h s = b := by
  obtain ⟨g,hg,e⟩ := Oka.exists_germAt_representative b p.val
  obtain ⟨T,k,ht,hm⟩ := mem_nhds_iff.mp hg.eventually_analyticAt
  let U : Opens Ω := ⟨Subtype.val ⁻¹' T,ht.preimage continuous_subtypeVal⟩
  have ha : AnalyticOnNhd ℂ g (ambientOpen Ω U) := by
    rintro _ ⟨x,hx,rfl⟩
    exact k hx
  exact ⟨U,hm,sectionOfAnalytic Ω U g ha,(sectionAt_ofAnalytic _ _ _).trans e⟩

theorem stalk_model (p : Ω) :
    ∃ e : ringAt (sheaf Ω) p ≃+* HolGerm E,
      ∀ (U : Opens Ω) (h : p ∈ U) (s : Coeff (sheaf Ω) U),
        e (germR (sheaf Ω) h s) = sectionAt h s :=
  Oka.StalkModel.equiv (Y := ↥Ω) (sheaf Ω).obj p (fun _ h ↦ sectionAt h)
    (fun i h s ↦ sectionAt_restrict i.le h s) (fun _ h ↦ sectionAt_local_eq h)
    (realize_germ p) (fun _ h ↦ map_add (sectionAt h)) (fun _ h ↦ map_mul (sectionAt h))

def stalkEquiv (p : Ω) : ringAt (sheaf Ω) p ≃+* HolGerm E := (stalk_model p).choose

theorem stalkEquiv_germ (h : p ∈ U) (s : Coeff (sheaf Ω) U) :
    stalkEquiv p (germR (sheaf Ω) h s) = sectionAt h s :=
  (stalk_model p).choose_spec _ h s

end ANNS.ChapterIII.Holomorphic
