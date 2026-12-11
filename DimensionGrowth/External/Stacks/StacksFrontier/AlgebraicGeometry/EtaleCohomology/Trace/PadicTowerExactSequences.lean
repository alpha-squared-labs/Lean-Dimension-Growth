/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.PadicCoefficientTower
public import StacksFrontier.CategoryTheory.Abelian.StrictLAdicTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerSystem

/-! Strictness and the short exact sequences of the integral coefficient tower. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.LAdicTower CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
universe u
namespace Stacks.EtaleCohomology
attribute [local instance] moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]

/-- The levels of an ℓ-adic sheaf are killed by the powers of `ℓ`, on Mathlib's site. -/
theorem LAdicSheaf.padicTower_annihilated (F : LAdicSheaf B X ℓ) (n : ℕ) :
    ℓ ^ (n + 1) • 𝟙 (towerObj (LAdicSheaf.padicTower B X ℓ F) n) = 0 := by
  let R := etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) X.obj
  let eA := (sheafEquivRestrictScalarsIso B X.obj X.property
    (PadicInt.toZModPow (p := ℓ) (n + 1))).app (F.level n)
  have h0 : ℓ ^ (n + 1) • 𝟙 (R.obj (LAdicSheaf.etaleLevel B X ℓ F n)) = 0 := by
    rw [← R.map_id, ← R.map_nsmul,
      zmodSheaf_nsmul_id X.obj.smallEtaleTopology (ℓ ^ (n + 1)) (LAdicSheaf.etaleLevel B X ℓ F n),
      R.map_zero]
  change ℓ ^ (n + 1) • 𝟙 ((sheafCompose (SmallEtale.topology B X.obj X.property)
    (ModuleCat.restrictScalars.{u + 1} (PadicInt.toZModPow (p := ℓ) (n + 1))) ⋙
      (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor).obj
        (F.level n)) = 0
  rw [← cancel_epi eA.hom, comp_zero, Preadditive.comp_nsmul, Category.comp_id,
    ← Category.id_comp eA.hom, ← Preadditive.nsmul_comp]
  exact (congrArg (· ≫ eA.hom) h0).trans zero_comp

/-- The transition of the tower of levels is the quotient by `ℓⁿ⁺¹`. -/
def LAdicSheaf.padicTowerIsCokernel (F : LAdicSheaf B X ℓ) (n : ℕ) :
    IsColimit (CokernelCofork.ofπ _
      (nsmul_id_comp_eq_zero (LAdicSheaf.padicTower_annihilated B X ℓ F) n)) := by
  let R := etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1 + 1)) X.obj
  have h₀ := LAdicSheaf.etaleTransitionIsCokernel B X ℓ F n
  have h₁ := isColimitCoforkMapOfIsColimit' R (LAdicSheaf.etaleTransition_condition B X ℓ F n) h₀
  have hf : R.map ((ℓ ^ (n + 1)) • 𝟙 (LAdicSheaf.etaleLevel B X ℓ F (n + 1))) =
      (ℓ ^ (n + 1)) • 𝟙 (R.obj (LAdicSheaf.etaleLevel B X ℓ F (n + 1))) := by
    rw [R.map_nsmul, R.map_id]
  have h₂ := isColimitCokernelCoforkOfEq hf _ h₁
  let eB := (sheafEquivRestrictScalarsIso B X.obj X.property
    (PadicInt.toZModPow (p := ℓ) (n + 1 + 1))).app (F.level (n + 1))
  let eA := (sheafEquivRestrictScalarsIso B X.obj X.property
    (PadicInt.toZModPow (p := ℓ) (n + 1))).app (F.level n)
  let c := (etaleModuleRestrictScalarsComp (PadicInt.toZModPow (p := ℓ) (n + 1 + 1))
    (Stacks.InverseSystem.levelCast ℓ n) (PadicInt.toZModPow (p := ℓ) (n + 1))
    (toZModPow_succ_comp ℓ n) X.obj).app (LAdicSheaf.etaleLevel B X ℓ F n)
  have hf' : ((ℓ ^ (n + 1)) • 𝟙 (towerObj (LAdicSheaf.padicTower B X ℓ F) (n + 1))) ≫
      eB.symm.hom = eB.symm.hom ≫ ((ℓ ^ (n + 1)) • 𝟙 _) :=
    CategoryTheory.Abelian.nsmul_id_comp eB.symm.hom (ℓ ^ (n + 1))
  have hw : ((ℓ ^ (n + 1)) • 𝟙 (R.obj (LAdicSheaf.etaleLevel B X ℓ F (n + 1)))) ≫
      R.map (LAdicSheaf.etaleTransition B X ℓ F n) = 0 := by
    rw [← hf, ← R.map_comp, LAdicSheaf.etaleTransition_condition, R.map_zero]
  have h₃ := isColimitCokernelCoforkConj ((ℓ ^ (n + 1)) • 𝟙 _)
    (R.map (LAdicSheaf.etaleTransition B X ℓ F n)) hw h₂ eB.symm (c ≪≫ eA) _ hf'
    (conj_cokernel_condition _ _ hw eB.symm (c ≪≫ eA) _ hf')
  refine isColimitCokernelCoforkOfEqπ ?_ _ h₃
  refine Eq.trans ?_ (LAdicSheaf.padicTower_map_succ B X ℓ F n).symm
  refine (cancel_mono eA.inv).1 ?_
  simp only [Iso.symm_hom, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (LAdicSheaf.sheafEquiv_map_padicTransition B X ℓ F n).symm

/-- **The tower of levels of an ℓ-adic sheaf is a strict ℓ-adic tower.** -/
theorem LAdicSheaf.padicTower_isStrict (F : LAdicSheaf B X ℓ) :
    IsStrict (LAdicSheaf.padicTower B X ℓ F) ℓ :=
  IsStrict.of_isCokernel (LAdicSheaf.padicTower_annihilated B X ℓ F)
    (LAdicSheaf.padicTowerIsCokernel B X ℓ F)

/-- **The levels of an ℓ-adic sheaf with flat levels stay flat on Mathlib's site as sheaves of
`ℤ_ℓ`-modules.** -/
theorem LAdicSheaf.powExact_padicTower (F : LAdicSheaf B X ℓ)
    (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n)) (n : ℕ) :
    PowExact ℓ (n + 1) (towerObj (LAdicSheaf.padicTower B X ℓ F) n) := by
  let R := etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1)) X.obj
  let eA : R.obj (LAdicSheaf.etaleLevel B X ℓ F n) ≅ towerObj (LAdicSheaf.padicTower B X ℓ F) n :=
    (sheafEquivRestrictScalarsIso B X.obj X.property (PadicInt.toZModPow (p := ℓ) (n + 1))).app
      (F.level n)
  exact powExact_of_iso eA (PowExact.map R
    (zmodSheaf_nsmul_id X.obj.smallEtaleTopology (ℓ ^ (n + 1)) (LAdicSheaf.etaleLevel B X ℓ F n))
    (hF n))

variable (F : LAdicSheaf B X ℓ)
  (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))

/-- The short exact sequence `0 → F_a → F_{a+b+1} → F_b → 0` of the levels of `F`. -/
abbrev LAdicSheaf.levelSES (a b : ℕ) : ShortComplex (EtaleModules.{u, 0} ℤ_[ℓ] X.obj) :=
  ShortComplex.mk
    (verschiebungMap (LAdicSheaf.padicTower B X ℓ F)
      (LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung (show a ≤ a + b + 1 by omega))
    (towerMap (LAdicSheaf.padicTower B X ℓ F) (show b ≤ a + b + 1 by omega))
    ((LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebungMap_towerMap_eq_zero a b _ rfl)

include hF in
/-- For an ℓ-adic sheaf with flat levels, the sequence `0 → F_a → F_{a+b+1} → F_b → 0` is short
exact. -/
theorem LAdicSheaf.levelSES_shortExact (a b : ℕ) :
    (LAdicSheaf.levelSES B X ℓ F a b).ShortExact :=
  (LAdicSheaf.padicTower_isStrict B X ℓ F).shortExact (LAdicSheaf.powExact_padicTower B X ℓ F hF)
    a b _ rfl

end Stacks.EtaleCohomology

end
