module

public import ANNS.ChapterIII.MonomialSystemPowers

/-! # ANNS III.2.71–72. One blow-up resolves equal powers in every codimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} (c : Panel π y a)

open Along
variable {i j : Fin m} {A B : Set R.space}

variable {i₀ : ι} {u : ι → ℕ} {w : σ → ι → ℕ}

variable [Fintype ι]

variable {K : Set R.space}

theorem Boundary.power_log (h : Boundary D) (hc : C.Nonempty) (hd : 0 < n)
    (a : Stage π (stratum D C)) :
    LogResolution (ideal D (powers C (fun _ => n))) π := by
  have he := h.power_support (C := C) (fun _ => n) (fun _ => hd)
  refine log_of_principal h.manifold (h.ideal_coherent _).1 (by rw [he]; exact a) ?_
  intro z
  rw [h.power_pull n hc a]
  have k := h.up hc a
  have ht := invertible_hypersurface (R := T) (A := π.val.base ⁻¹' stratum D C)
    ⟨k.manifold,k.analytic none,(k.one none).2⟩
  obtain ⟨s,_,hs⟩ := (invertible_iff_local.mp ht).germs z
  rw [hs,Ideal.span_singleton_pow]
  exact ⟨⟨_,rfl⟩⟩

theorem Boundary.one_blow (h : Boundary D) (hc : C.Nonempty) (hd : 0 < n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π (stratum D C) ∧ LogResolution (ideal D (powers C (fun _ => n))) π ∧
      ∀ z, (extendIdeal π (ideal D (powers C (fun _ => n)))).atPoint z =
        (vanishing T (π.val.base ⁻¹' stratum D C)).atPoint z ^ n := by
  obtain ⟨T,π,a,_⟩ := h.blow hc
  exact ⟨T,π,a,h.power_log hc hd a,h.power_pull n hc a⟩

theorem coordinate_powers (Ω : Opens (H m)) {C : Finset (Fin m)}
    (hc : C.Nonempty) (hd : 0 < n) :
    ∃ (I : DefiningIdeal (model Ω)), I.IsCoherent ∧
      (∀ p : Ω, I.atPoint p = ⨆ i : C, Ideal.span {variableGerm p i.val ^ n}) ∧
      ∃ (T : LocRingSpC) (π : T ⟶ model Ω),
        Stage π (stratum (plane Ω) C) ∧ LogResolution I π ∧
        ∀ z, (extendIdeal π I).atPoint z =
          (vanishing T (π.val.base ⁻¹' stratum (plane Ω) C)).atPoint z ^ n := by
  let h := coordinate_boundary Ω
  refine ⟨_,h.ideal_coherent _,?_,h.one_blow hc hd⟩
  intro p
  rw [h.power_stalk]
  exact iSup_congr fun i => by rw [branch,plane_ideal,Ideal.span_singleton_pow]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
