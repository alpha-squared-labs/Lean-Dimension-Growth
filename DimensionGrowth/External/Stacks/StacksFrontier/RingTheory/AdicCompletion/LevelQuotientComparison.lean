/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.RingTheory.AdicCompletion.KerEval

/-! Quotients by powers of an ideal before and after completion or scalar isomorphism. -/

@[expose] public noncomputable section
namespace Rig

/-- The canonical map to an adic completion is bijective on every level-`n` quotient. -/
theorem bijective_quotientMap_pow_algebraMap_adicCompletion {T : Type*} [CommRing T]
    (K : Ideal T) (hK : K.FG) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap ((K ^ n).map (algebraMap T (AdicCompletion K T)))
      (algebraMap T (AdicCompletion K T)) Ideal.le_comap_map) := by
  let That := AdicCompletion K T
  let φ : T →+* That := algebraMap T That
  let e : (That ⧸ (K ^ n).map φ) ≃+* (T ⧸ K ^ n) :=
    (Ideal.quotEquivOfEq (AdicCompletion.ker_evalₐ_eq_map_pow K hK n).symm).trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.surjective_evalₐ K n))
  have he (y : That) : e (Ideal.Quotient.mk ((K ^ n).map φ) y) =
      AdicCompletion.evalₐ K n y := by
    simp only [e, RingEquiv.trans_apply]
    rfl
  have hinv : Ideal.quotientMap ((K ^ n).map φ) φ Ideal.le_comap_map = e.symm.toRingHom :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ by
      have hmk : e (Ideal.Quotient.mk ((K ^ n).map φ) (φ a)) =
          Ideal.Quotient.mk (K ^ n) a := by
        rw [he]; exact AdicCompletion.evalₐ_of K n a
      simp only [RingHom.comp_apply]
      refine e.injective ?_
      rw [Ideal.quotientMap_mk, hmk]
      exact (e.apply_symm_apply (Ideal.Quotient.mk (K ^ n) a)).symm)
  rw [hinv]
  exact e.symm.bijective

/-- Levelwise bijectivity is unaffected by an isomorphism of the target. -/
theorem bijective_quotientMap_pow_of_ringEquiv {X Y Z : Type*} [CommRing X] [CommRing Y]
    [CommRing Z] (φ : X →+* Y) (ε : Y ≃+* Z) (J : Ideal X) (n : ℕ)
    (h : Function.Bijective (Ideal.quotientMap ((J ^ n).map (ε.toRingHom.comp φ))
      (ε.toRingHom.comp φ) Ideal.le_comap_map)) :
    Function.Bijective (Ideal.quotientMap ((J ^ n).map φ) φ Ideal.le_comap_map) := by
  have hJ : (J ^ n).map (ε.toRingHom.comp φ) = ((J ^ n).map φ).map ε.toRingHom :=
    (Ideal.map_map _ _).symm
  let δ : (Y ⧸ (J ^ n).map φ) ≃+* (Z ⧸ (J ^ n).map (ε.toRingHom.comp φ)) :=
    Ideal.quotientEquiv _ _ ε hJ
  have heq : Ideal.quotientMap ((J ^ n).map (ε.toRingHom.comp φ)) (ε.toRingHom.comp φ)
        Ideal.le_comap_map =
      δ.toRingHom.comp (Ideal.quotientMap ((J ^ n).map φ) φ Ideal.le_comap_map) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
  have hpt (u : X ⧸ J ^ n) :
      Ideal.quotientMap ((J ^ n).map (ε.toRingHom.comp φ)) (ε.toRingHom.comp φ)
          Ideal.le_comap_map u =
        δ (Ideal.quotientMap ((J ^ n).map φ) φ Ideal.le_comap_map u) :=
    DFunLike.congr_fun heq u
  refine ⟨fun u v huv ↦ h.1 ?_, fun z ↦ ?_⟩
  · rw [hpt, hpt, huv]
  · obtain ⟨u, hu⟩ := h.2 (δ z)
    refine ⟨u, δ.injective ?_⟩
    rwa [← hpt]

end Rig

end
