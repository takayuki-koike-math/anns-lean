module

public import Oka.ForsterQuotient

/-! Lifting generators of a quotient by a single section to generators of the sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]

def linearStalk (f : M ⟶ N) (x : X) :
    let _ := StalkModule.structureAt X.scalars M x
    let _ := StalkModule.structureAt X.scalars N x
    G X.scalars M x →ₗ[StalkRing.stalk X.R x] G X.scalars N x :=
  let _ := StalkModule.structureAt X.scalars M x
  let _ := StalkModule.structureAt X.scalars N x
  { toFun := morph X.scalars x f
    map_add' := map_add _
    map_smul' := StalkModule.act_natural X.scalars x f }

theorem combine_generators (s : Sec M ⊤) (t : Fin k → Sec M ⊤)
    (v : Fin k → Sec (quotient (fun _ : Unit => s)) ⊤)
    (g : Thickening.Generates _ v)
    (e : ∀ j, action (quotientMap (fun _ : Unit => s)) ⊤ (t j) = v j) :
    Thickening.Generates M (Fin.cons s t : Fin (k+1) → Sec M ⊤) := by
  let a := fun _ : Unit => s
  let f := quotientMap a
  let r : Fin (k+1) → Sec M ⊤ := Fin.cons s t
  apply generates_of_germs X.scalars
  intro x hx
  let _ := StalkModule.structureAt X.scalars M x
  let _ := StalkModule.structureAt X.scalars (quotient a) x
  let P := Uniformity.familyAt X.scalars r hx
  let u := linearStalk f x
  have l : P.map u = ⊤ := by
    apply top_unique
    have h := germs_generate X.scalars g hx
    change Submodule.span _ (Set.range (germs X.scalars v hx)) = ⊤ at h
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.mem_map.mpr ⟨_,Uniformity.family_mem X.scalars r hx i.succ,?_⟩
    change morph X.scalars x f (ComplexStalk.germ X.scalars M hx (t i)) =
      ComplexStalk.germ X.scalars _ hx (v i)
    rw [morph_germ,e]
  have b : Uniformity.familyAt X.scalars a hx ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact Uniformity.family_mem X.scalars r hx 0
  change P = ⊤
  apply Submodule.eq_top_iff'.mpr
  intro z
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp (show u z ∈ P.map u by rw [l]; trivial)
  have j : u (z-w) = 0 := by rw [map_sub,he,sub_self]
  exact (sub_add_cancel z w) ▸ P.add_mem (b ((quotient_ker a x _).mp j)) hw

theorem lift_generators (H : IsStein X.A) (m : Coherent X.R M) (s : Sec M ⊤)
    (v : Fin k → Sec (quotient (fun _ : Unit => s)) ⊤) (g : Thickening.Generates _ v) :
    ∃ t : Fin (k+1) → Sec M ⊤, Thickening.Generates M t := by
  let f := quotientMap (fun _ : Unit => s)
  choose t e using fun i => lift_sections H f m (quotient_coherent m _) (v i)
  exact ⟨_,combine_generators s t v g e⟩
end Oka.Grauert.Forster
