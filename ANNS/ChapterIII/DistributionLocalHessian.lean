module

public import ANNS.ChapterIII.DistributionGlobalPotential
public import ANNS.ChapterIII.ClosedPositivePotentials

/-! # ANNS III.2.118. Local current primitives as actual sections on the manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Distribution

open Plurisubharmonic.PotentialCurrent

variable (a : (line A).Display)

theorem coefficient_injective :
    Injective (coeff (p := p) (q := q) a (le_refl a.base)) := by
  intro u v h
  apply (standard a).current_ext
  funext j
  rw [Subsingleton.elim j 0]
  exact h

theorem cut_coeff (ha : a.base ≤ U) (T : Opens X) (w : Sections A U p q) :
    coeff (a.cut T) le_rfl ((line A).restrictCurrent p q ((a.cut_le T).trans ha) w) =
      restrict (a.cut_domain_le T) (coeff a ha w) := by
  change w.val ⟨(standard a).cut T,(a.cut_le T).trans ha⟩ 0 = _
  rw [CurrentForm.change w _ (standard a) _ ha ((standard a).cut_le T),(standard a).transformCurrent_cut]
  rfl

theorem unit_degree (f : Current a.domain) :
    f ⊗ₜ[ℂ] (1 : Alg a.dim) ∈ Bidegree.forms (Current a.domain) a.dim 0 0 := by
  simpa only [Bidegree.word_zero,mul_one] using
    Bidegree.pure_mem f (0 : Fin 0 → H a.dim) (0 : Fin 0 → H a.dim)

def ofFunction (f : Current a.domain) : Sections A a.base 0 0 :=
  (standard a).assembleCurrent (fun _ ↦ f ⊗ₜ[ℂ] (1 : Alg a.dim))
    (fun _ ↦ unit_degree a f)

theorem ofFunction_coeff (f : Current a.domain) :
    coeff a le_rfl (ofFunction a f) = f ⊗ₜ[ℂ] (1 : Alg a.dim) :=
  congrFun ((standard a).assembleCurrent_column (fun _ ↦ f ⊗ₜ[ℂ] (1 : Alg a.dim))
    (fun _ ↦ unit_degree a f)) 0

theorem ofFunction_real {f : Current a.domain} (hf : barCurrent a.domain f = f) :
    bar (ofFunction a f) = ofFunction a f := by
  apply coefficient_injective a
  rw [coeff_bar,ofFunction_coeff,barField_basic,hf,map_one]

def Closed (w : Sections A U p q) : Prop :=
  ∀ a ha, Bidegree.d (currentDirection a.domain) (coeff a ha w) = 0

theorem closed_iff (w : Sections A U p q) : Closed w ↔ hol w = 0 ∧ anti w = 0 := by
  constructor
  · intro h
    constructor
    · apply coeff_ext
      intro a ha
      rw [coeff_hol,map_zero]
      exact (split_closed _ (typed a ha w) (h a ha)).1
    apply coeff_ext
    intro a ha
    rw [coeff_anti,map_zero]
    exact (split_closed _ (typed a ha w) (h a ha)).2
  rintro ⟨h,k⟩ a ha
  have l := congrArg (coeff a ha) h
  have j := congrArg (coeff a ha) k
  rw [coeff_hol,map_zero] at l
  rw [coeff_anti,map_zero] at j
  exact (congrArg₂ (· + ·) l j).trans (zero_add _)

theorem local_real (hx : x ∈ U) {w : Sections A U 1 1} (hw : Closed w) (hr : bar w = w) :
    ∃ V : Opens X,x ∈ V ∧ ∃ i : V ≤ U,
      ∃ f : Sections A V 0 0, bar f = f ∧
        (line A).restrictCurrent 1 1 i w = Complex.I • hessian f := by
  obtain ⟨b,hb⟩ := (line A).displays_cover x
  let c := b.cut U
  have hc : x ∈ c.base := ⟨hb,hx⟩
  have ha : c.base ≤ U := b.cut_in U
  have he := congrArg (coeff c ha) hr
  rw [coeff_bar] at he
  obtain ⟨D,hd,i,f,hf,e⟩ := Potentials.lemma_2_118_current (c.to_domain hc)
    (typed c ha w) (hw c ha) he
  obtain ⟨T,hT,rfl⟩ := c.cut_domain_exists i hc hd
  refine ⟨_,hT,(c.cut_le T).trans ha,ofFunction (c.cut T) f,ofFunction_real _ hf,?_⟩
  apply coefficient_injective (c.cut T)
  rw [cut_coeff c ha,map_smul,hessian,LinearMap.comp_apply,coeff_hol,coeff_anti,ofFunction_coeff]
  exact e

end Distribution

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
