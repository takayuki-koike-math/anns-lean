module

public import ANNS.ChapterIII.KazamaNaturality
public import ANNS.ChapterIII.UnderlyingSmooth

/-! # ANNS III.2.198–200. The ambient quotient of ℂ* × ℂ by all integral iterates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}

abbrev upstairs : Set (ℂ × ℂ) := {x | x.1 ≠ 0}
theorem open_upstairs : IsOpen upstairs := isOpen_ne_fun continuous_fst continuous_const
abbrev Source := ↥upstairs

def iterate (a u : ℂ) (n : ℤ) := twist (a^n) (u^n)

theorem iter_zero : iterate a u 0 x = x := by simp [iterate,twist]
theorem iter_one : iterate a u 1 x = twist a u x := by simp [iterate]

include A hu in
theorem iter_comp (n m : ℤ) :
    iterate a u n (iterate a u m x) = iterate a u (n+m) x := by
  simp only [iterate,twist,zpow_add₀ A.nz,zpow_add₀ (nonzero hu),mul_assoc]

def deck (A : Windows a) (u : ℂ) (n : ℤ) (x : Source) : Source :=
  ⟨iterate a u n x.val,mul_ne_zero (zpow_ne_zero n A.nz) x.property⟩

theorem deck_cont (u : ℂ) (n : ℤ) : Continuous (deck A u n) :=
  ((show Differentiable ℂ (twist (a^n) (u^n)) from twist_diff _ _).continuous.comp
    continuous_subtypeVal).subtype_mk _

include hu in
theorem deck_mul (n m : ℤ) (x : Source) :
    deck A u n (deck A u m x) = deck A u (n+m) x := Subtype.ext (iter_comp A hu n m)

theorem deck_id (u : ℂ) (x : Source) : deck A u 0 x = x := Subtype.ext iter_zero

def relation (A : Windows a) (hu : ‖u‖ = 1) : Setoid Source where
  r x y := ∃ n : ℤ,deck A u n x = y
  iseqv := by
    refine ⟨fun x => ⟨0,deck_id A u x⟩,?_,?_⟩
    · rintro x _ ⟨n,rfl⟩
      exact ⟨-n,by rw [deck_mul A hu,neg_add_cancel,deck_id]⟩
    rintro x _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨m+n,(deck_mul A hu m n x).symm⟩

abbrev Total (A : Windows a) (hu : ‖u‖ = 1) := _root_.Quotient (relation A hu)

def project (x : Source) : Total A hu := _root_.Quotient.mk _ x

theorem same (x y : Source) :
    project A hu x = project A hu y ↔ ∃ n : ℤ,deck A u n x = y :=
  ⟨fun h => _root_.Quotient.exact h,fun h => _root_.Quotient.sound (s:=relation A hu) h⟩

theorem project_quotient : IsQuotientMap (project A hu) := isQuotientMap_quotient_mk'

theorem project_open : IsOpenMap (project A hu) := by
  intro S h
  apply (project_quotient A hu).isOpen_preimage.mp
  have e : project A hu ⁻¹' (project A hu '' S) = ⋃ n : ℤ, deck A u n ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨n,rfl⟩ := (same A hu x y).mp he.symm
      exact mem_iUnion.mpr ⟨n,hy⟩
    intro j
    obtain ⟨n,k⟩ := mem_iUnion.mp j
    exact ⟨_,k,((same A hu _ _).mpr ⟨n,rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun n => h.preimage (deck_cont A u n)

theorem project_openQuotient : IsOpenQuotientMap (project A hu) :=
  ⟨(project_quotient A hu).surjective,(project_quotient A hu).continuous,project_open A hu⟩

instance : SecondCountableTopology (Total A hu) :=
  (project_openQuotient A hu).secondCountableTopology
instance : LocallyCompactSpace (Total A hu) := by
  let _ := open_upstairs.locallyCompactSpace
  exact (project_openQuotient A hu).locallyCompactSpace

def π (x : ℂ × ℂ) : Total A hu :=
  if e : x ∈ upstairs then project A hu ⟨x,e⟩ else project A hu ⟨(1,0),one_ne_zero⟩

theorem π_eq (hx : x ∈ upstairs) : π A hu x = project A hu ⟨x,hx⟩ := dite_eq_left hx

theorem π_fibres (hx : x ∈ upstairs) (hy : y ∈ upstairs) :
    π A hu x = π A hu y ↔ ∃ n : ℤ,iterate a u n x = y := by
  rw [π_eq A hu hx,π_eq A hu hy,same]
  exact exists_congr fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem π_cont : ContinuousOn (π A hu) upstairs := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (project_quotient A hu).continuous.congr fun x => (π_eq A hu x.property).symm

theorem π_open {S : Set (ℂ × ℂ)} (h : IsOpen S) (i : S ⊆ upstairs) :
    IsOpen (π A hu '' S) := by
  have e : π A hu '' S = project A hu '' (Subtype.val ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,i hx⟩,hx,(π_eq A hu (i hx)).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,π_eq A hu x.property⟩
  rw [e]
  exact project_open A hu _ (h.preimage continuous_subtypeVal)

end ANNS.ChapterIII.Kazama.Suspension

