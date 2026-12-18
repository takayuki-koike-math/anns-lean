module

public import ANNS.ChapterIII.ProjectionData
public import Mathlib.Topology.Covering.Basic

/-! # ANNS III.2.43. The actual projection on a restricted set, its finite fibres and properness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

def overSet (π : V → B) (Z : Set V) (U : Set B) := {x | x ∈ Z ∧ π x ∈ U}

def onBase (π : V → B) (Z : Set V) (U : Set B) (x : overSet π Z U) : U :=
  ⟨π x,x.property.2⟩

variable {U : Set B}

def pointEquiv (π : V → B) (Z : Set V) (p : U) :
    (onBase π Z U ⁻¹' {p}) ≃ Points π Z p.val where
  toFun x := ⟨x.val.val,x.val.property.1,congrArg Subtype.val (show onBase _ _ _ _ = p from x.property)⟩
  invFun z := ⟨⟨z.val,z.property.1,by rw [z.property.2]; exact p.property⟩,Subtype.ext z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_fibre (p : U) (hf : FiniteAt π Z p.val) : (onBase π Z U ⁻¹' {p}).Finite := by
  let : Finite (Points π Z p.val) := hf.finite
  exact Finite.of_injective _ (pointEquiv π Z p).injective

theorem closed_projection (h : ∀ p ∈ U, FiniteAt π Z p) : IsClosedMap (onBase π Z U) := by
  intro s hs
  obtain ⟨F,hF,rfl⟩ := isClosed_induced_iff.mp hs
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hf := h _ y.property
  have hn (z) (hz : z ∈ Points π Z y.val) : ∀ᶠ w in 𝓝 z, w ∉ F := by
    apply hF.isOpen_compl.eventually_mem
    exact fun hz' ↦ hy ⟨⟨z,hz.1,by rw [hz.2]; exact y.property⟩,hz',Subtype.ext hz.2⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually (hf.closed hn)] with v hv
  rintro ⟨z,hz,he⟩
  exact hv _ ⟨z.property.1,congrArg Subtype.val he⟩ hz

theorem proper_projection (h : ∀ p ∈ U, FiniteAt π Z p) : IsProperMap (onBase π Z U) := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨?_,closed_projection h,fun p ↦ (finite_fibre p (h _ p.property)).isCompact⟩
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun z ↦
    ((h _ z.property.2).hol _ ⟨z.property.1,rfl⟩).continuousAt.comp continuous_subtypeVal.continuousAt

end ANNS.ChapterIII.Parametrization
