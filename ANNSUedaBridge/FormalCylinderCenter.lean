module

public import ANNSUedaBridge.FormalCylinderSeries
public import ANNSUedaBridge.FormalAdicProposition

/-! # ANNS IV.2.10. Completion of the product along the zero section -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

/-- U × ℂʳ in the coordinates of ℂᵈ⁺ʳ. -/
def tube (U : Opens (E d)) (r : ℕ) : Opens (E (d+r)) :=
  ⟨base d r ⁻¹' U,U.isOpen.preimage (base d r).continuous⟩

abbrev ambient (U : Opens (E d)) (r : ℕ) := model (tube U r)

theorem complex (U : Opens (E d)) (r : ℕ) : IsComplexSpace (ambient U r) :=
  example_2_31_i (example_2_3_domain _)

def normalSection (U : Opens (E d)) (r : ℕ) (i : Fin r) :
    HolRing (U:=tube U r) ⊤ :=
  analyticSection ⊤ (fun z => z (Fin.natAdd d i))
    (fun _ _ => Oka.Grauert.Coordinate.analytic_coord _ _)

def equations (U : Opens (E d)) (r : ℕ) : DefiningIdeal (ambient U r) :=
  DefiningIdeal.generated (R:=ambient U r) (normalSection U r)

theorem coherent (U : Opens (E d)) (r : ℕ) : (equations U r).IsCoherent :=
  DefiningIdeal.generated_coherent _ (complex U r).coherent

theorem support (z : tube U r) :
    z ∈ (equations U r).support ↔ ∀ i : Fin r, z.val (Fin.natAdd d i) = 0 := by
  rw [equations,DefiningIdeal.generated_support]
  have v (i : Fin r) : (ambient U r).value (U:=⊤) ⟨z,trivial⟩ (normalSection U r i)
      = z.val (Fin.natAdd d i) := Atlas.value (normalSection U r i) ⟨z,trivial⟩
  exact forall_congr' fun i => by rw [v i]

abbrev space (U : Opens (E d)) (r : ℕ) := FormalSpace.object (equations U r)

theorem formal (U : Opens (E d)) (r : ℕ) : Intrinsic.IsFormal (space U r) :=
  FormalSpace.formal (complex U r) (coherent U r)

abbrev Center (U : Opens (E d)) (r : ℕ) := (equations U r).base

def embed (U : Opens (E d)) (r : ℕ) (x : U) : Center U r :=
  ⟨⟨axis d r x.val,show base d r (axis d r x.val) ∈ U by rw [base_axis]; exact x.property⟩,
    (support _).mpr (axis_right x.val)⟩

def project (U : Opens (E d)) (r : ℕ) (p : Center U r) : U :=
  ⟨base d r p.val.val,p.val.property⟩

theorem left (x : U) : project U r (embed U r x) = x := Subtype.ext (base_axis x.val)

theorem right (p : Center U r) : embed U r (project U r p) = p :=
  Subtype.ext (Subtype.ext ((transverse _).mp ((support _).mp p.property)))

def center (U : Opens (E d)) (r : ℕ) : U ≃ₜ Center U r where
  toFun := embed U r
  invFun := project U r
  left_inv := left
  right_inv := right
  continuous_toFun := (((axis d r).continuous.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun := ((base d r).continuous.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
