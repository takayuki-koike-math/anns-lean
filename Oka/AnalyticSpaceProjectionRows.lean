module

public import Oka.AnalyticSpaceProjectionFamily
public import Oka.FibreStalkFaithful

/-! Cokernel comparison for finite pushforward of Godement resolutions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (v : N ⟶ push f.lift.σ M)

theorem last_iso {C : Type*} [Category* C] [Preadditive C] [Balanced C]
    (S T : ShortComplex C) (h : T.Exact) [Epi S.g] [Epi T.g]
    (a : S.X₁ ⟶ T.X₁) (b : S.X₂ ⟶ T.X₂) (c : S.X₃ ⟶ T.X₃) [Epi a] [IsIso b]
    (l : a ≫ T.f = S.f ≫ b) (r : b ≫ T.g = S.g ≫ c) : IsIso c := by
  have z : T.f ≫ inv b ≫ S.g = 0 := by
    rw [← cancel_epi a,← Category.assoc,l,Category.assoc,IsIso.hom_inv_id_assoc,S.zero,comp_zero]
  let d := h.desc (inv b ≫ S.g) z
  have td : T.g ≫ d = inv b ≫ S.g := h.g_desc _ _
  refine ⟨⟨d,?_,?_⟩⟩
  · rw [← cancel_epi S.g,← Category.assoc,← r,Category.assoc,td,IsIso.hom_inv_id_assoc,
      Category.comp_id]
  · rw [← cancel_epi T.g,← Category.assoc,td,Category.assoc,← r,IsIso.inv_hom_id_assoc,
      Category.comp_id]

theorem quotient_iso (e : FiniteOver f.base) [IsIso v] :
    IsIso (Ringed.quotient f.lift.σ Y.scalars X.scalars v) := by
  let S := Godement.row Y.scalars N
  let T := Godement.row X.scalars M
  let d := direct f.lift.σ
  let _ : Epi S.g := (Godement.row_exact Y.scalars N).epi_g
  let _ : Epi (T.map d).g := (FibreStalk.push_epi f.lift.σ Y.scalars X.scalars
    (RingHom.ext f.constants) e T.g).mpr (Godement.row_exact X.scalars M).epi_g
  let _ := discontinuous_iso f v e
  exact last_iso S (T.map d)
    (push_exact f.lift.σ e T (Godement.row_exact X.scalars M).exact) v
    (Ringed.discontinuous f.lift.σ Y.scalars X.scalars v) (Ringed.quotient f.lift.σ Y.scalars X.scalars v)
    (Ringed.insert f.lift.σ Y.scalars X.scalars v).symm
    (Ringed.quotient_comm f.lift.σ Y.scalars X.scalars v).symm
end Projection
end Oka.Grauert.AnalyticSpace
