module

public import ANNSUedaBridge.AdicHolFormal

/-! # ANNS IV.2.20–24. Holomorphic coefficient functions form a sheaf of formal series -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

def regular : TopCat.LocalPredicate (X:=TopCat.of ℂ) (fun _ => ℕ → ℂ) where
  pred f := ∀ n, (fun z => f z n) ∈ hol _
  res := by
    intro A B i f h n
    exact (restrict i.le (⟨_,h n⟩ : Hol B)).property
  locality := by
    intro A f h n
    change AnalyticOnNhd ℂ (extZero (fun z => f z n)) (A : Set ℂ)
    intro z hz
    obtain ⟨B,hb,i,b⟩ := h ⟨z,hz⟩
    have e := represented (⟨_,b n⟩ : Hol B) z hb
    apply e.congr
    filter_upwards [B.isOpen.mem_nhds hb] with x hx
    rw [ext_eq _ hx,ext_eq _ (i.le hx)]
    rfl

def unpack (U : Opens ℂ) :
    PowerSeries (Hol U) ≃ {f : U → ℕ → ℂ // regular.pred f} where
  toFun a := ⟨fun z n => (PowerSeries.coeff n a).val z,fun n => (PowerSeries.coeff n a).property⟩
  invFun f := PowerSeries.mk (fun n => (⟨_,f.property n⟩ : Hol U))
  left_inv a := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk]
  right_inv f := by
    apply Subtype.ext
    funext z n
    change (PowerSeries.coeff n (PowerSeries.mk (fun k => (⟨_,f.property k⟩ : Hol U)))).val z = _
    rw [PowerSeries.coeff_mk]

def underlying : (formal ⋙ forget CommRingCat) ≅ TopCat.subpresheafToTypes regular.toPrelocalPredicate :=
  NatIso.ofComponents (fun A => (unpack A.unop).toIso) (fun _ => rfl)

def sheaf : (TopCat.of ℂ).Sheaf CommRingCat.{0} :=
  ⟨formal,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat) _).mpr
    (TopCat.Presheaf.isSheaf_of_iso underlying.symm (TopCat.subpresheafToTypes.isSheaf regular))⟩

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
