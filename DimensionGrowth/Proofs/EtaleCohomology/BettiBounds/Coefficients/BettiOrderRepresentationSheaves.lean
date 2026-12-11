/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderRepresentationLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierCharacterSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierCoefficientVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiEpimorphicTowerComparison
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicTowerExactSequences
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.MatrixContinuousModuleScalarSplitting
public import Mathlib.Algebra.Module.ZMod

/-! The weighted deck image of the Artin–Schreier cover at every positive
precision is the finite sheaf of the original order lattice after restriction
to dyadic residue coefficients. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.GroupCohomology Stacks.ArtinSchreier
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] characterOrder characterCoefficientField twoAdicLift

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Q" n:arg => characterOrderLevel ι ψ (n+1)
local notation "Z" n:arg => ZMod (2^(n+1))
local notation "I" => Ideal.span ({(2:(O))} : Set (O))

def orderLevelResidueMap (n : ℕ) : (Z n) →+* (Q n) :=
  (orderLevelMap ι ψ (n+1)).comp (algebraMap (Z n) (Level k (n+1)))

theorem orderLevelResidueMap_comp (n : ℕ) :
    (orderLevelResidueMap ι ψ n).comp (PadicInt.toZModPow (n+1)) =
      (Ideal.Quotient.mk ((I)^(n+1))).comp (algebraMap ℤ_[2] (O)) := by
  apply RingHom.ext
  intro z
  let r := algebraMap ℤ_[2] (Integral k) z
  have h := DFunLike.congr_fun (orderLevelMap_comp ι ψ (n+1)) r
  change (orderLevelMap ι ψ (n+1)) ((modPow k (n+1)) r) =
    Ideal.Quotient.mk ((I)^(n+1)) (characterOrderMap ι ψ r) at h
  have hx : modPow k (n+1) r = algebraMap (Z n) (Level k (n+1)) (PadicInt.toZModPow (n+1) z) := by
    simp only [r, modPow, change, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self_apply, MonoidAlgebra.mapRingHom_single]
  rw [hx, (characterOrderMap ι ψ).commutes z] at h
  exact h

variable {L A : Type} [Field L] [Fintype L] [Algebra k L] [CommRing A] [Algebra L A]
  [ConnectedSpace (Spec (.of A))] (P : A) (x : GeometricPoint (Spec (.of A)))
local notation "ch" n:arg => orderTraceCharacterLevel ι ψ L (n+1)
local notation "lift₀" => fibreLift (k:=L) P x
local notation "θ" n:arg => artinSchreierCharacter L A P (ch n) x (lift₀)
local notation "hθ" n:arg => isOpen_ker_artinSchreierCharacter L A P (Q n) (ch n) x (lift₀)
local notation "M" n:arg => characterContinuousModule (Q n) (θ n) (hθ n)
local notation "σ" => orderPhaseRepresentation (L:=L) ι ψ P x
local notation "cont" => orderPhaseRepresentation_continuous (L:=L) ι ψ P x
local notation "H" n:arg => levelModule.{1,1} (σ) (cont) (n+1)
local notation "res" n:arg => orderLevelResidueMap ι ψ n
local notation "G" => EtaleFundamentalGroup (Spec (.of A)) x

theorem orderFiniteCharacter_value (n : ℕ) (g : (G)) :
    ((θ n) g : (Q n)) = Ideal.Quotient.mk ((I)^(n+1)) (orderPhaseMonodromy (L:=L) ι ψ P x g) := rfl

def orderCharacterLevelModuleIso (n : ℕ) :
    finiteTypeContinuousModuleRestrictScalars (res n) (M n) ≅ (H n) := by
  let N := finiteTypeContinuousModuleRestrictScalars (res n) (M n)
  let e : N.obj.obj.obj.V ≃+ (H n).obj.obj.obj.V :=
    AddEquiv.ulift.trans ((orderResidueCoordinates ι ψ n).trans AddEquiv.ulift.symm)
  let b : N.obj.obj.obj.V ≃ₗ[Z n] (H n).obj.obj.obj.V :=
    { e with map_smul' := ZMod.map_smul e.toAddMonoidHom }
  refine finiteTypeContinuousModuleIsoOfLinearEquiv (Z n) b ?_
  intro g v
  apply ULift.ext
  exact orderResidueCoordinates_action (L:=L) ι ψ P x n g v.down

variable (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
local notation "V" => Spec (.of A)
local notation "U" => B.obj (V) hA
local notation "et" => (ArtinSchreierTwist.finiteEtale_fibre L A P).1
local notation "F" n:arg => ArtinSchreierTwist.characterSheaf P (et) (ch n)
local notation "up" n:arg => sheafCompose (V).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Q n))
local notation "rF" n:arg => (etaleModuleRestrictScalars (res n) (V)).obj ((up n).obj (F n))

theorem orderWeightedSheaf_levelIso [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [Nontrivial A] (n : ℕ) :
    Nonempty ((rF n) ≅ (lisseEtaleSheaf B (U) x (Z n)).obj (H n)) := by
  obtain ⟨e⟩ := multiplierCharacterSheafIso P (ch n) B hA (et) x (lift₀)
  exact ⟨(etaleModuleRestrictScalars (res n) (V)).mapIso e ≪≫
    lisseEtaleSheafRestrictScalarsModuleIso B (U) x (res n) (M n) ≪≫
      (lisseEtaleSheaf B (U) x (Z n)).mapIso (orderCharacterLevelModuleIso (L:=L) ι ψ P x n)⟩

open Opposite CategoryTheory.Limits CategoryTheory.LAdicTower CategoryTheory.Abelian
local notation "q" n:arg => Ideal.Quotient.mk ((I)^(n+1))
local notation "π" n:arg => PadicInt.toZModPow (p:=2) (n+1)
local notation "liftO" => sheafCompose (V).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "dy" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (V)
local notation "R" n:arg => etaleModuleRestrictScalars (π n) (V)
variable [Nontrivial A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
variable [shV : ∀ (n : ℕ) (T : B.Scheme) (W : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over W) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2^(n+1))))]
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "orderSheaf" => orderPhaseAdicSheaf (L:=L) ι ψ P x B hA
local notation "weighted" => Deligne.positivePrecision ⋙ orderTraceDiagram ι ψ L P ⋙ (liftO) ⋙ (dy)
local notation "adic" => LAdicSheaf.padicTower B (U) 2 (orderSheaf)

private def orderPhasePadicLevel (n : ℕ) :
    (R n).obj ((lisseEtaleSheaf B (U) x (Z n)).obj (H n)) ≅ (adic).obj (op n) :=
  (sheafEquivRestrictScalarsIso B (U).obj (U).property (π n)).app ((orderSheaf).level n)

omit shV shT in
theorem orderPhaseDiagram_dyadicLevel (n : ℕ) : Nonempty ((weighted).obj (op n) ≅ (adic).obj (op n)) := by
  let original := (up n).obj (F n)
  let r := (q n).comp (algebraMap ℤ_[2] (O))
  let e := (etaleModuleRestrictScalarsComp (algebraMap ℤ_[2] (O)) (q n) r rfl (V)).app original
  let e' := (etaleModuleRestrictScalarsComp (π n) (res n) r (orderLevelResidueMap_comp ι ψ n).symm (V)).app original
  obtain ⟨c⟩ := orderWeightedSheaf_levelIso (L:=L) ι ψ P x B hA n
  exact ⟨e ≪≫ e'.symm ≪≫ (R n).mapIso c ≪≫ orderPhasePadicLevel (L:=L) ι ψ P x B hA n⟩

omit shV shT [Nontrivial A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] in
private theorem orderPhasePadic_finiteEnd (n : ℕ) :
    Finite ((adic).obj (op n) ⟶ (adic).obj (op n)) := by
  let T := (H n)
  let Lr := lisseEtaleSheaf B (U) x (Z n)
  have : Finite (ToType T.obj.obj.obj.V) := (moduleCat_isFG_iff_finite (Z n) _).mp T.property
  have : Finite (T ⟶ T) := Finite.of_injective
    (fun f : T ⟶ T ↦ (fun v : T.obj.obj.obj.V ↦ f.hom.hom.hom.hom.hom v))
    (fun _ _ eq ↦ finiteTypeContinuousModule_hom_ext_apply (congrFun eq))
  have : (R n).Full := full_etaleModuleRestrictScalars_of_surjective (V) (ZMod.ringHom_surjective (π n))
  have : (R n).Faithful := inferInstanceAs (sheafCompose (V).smallEtaleTopology (ModuleCat.restrictScalars.{1} (π n))).Faithful
  let u := (Functor.FullyFaithful.ofFullyFaithful Lr).comp (Functor.FullyFaithful.ofFullyFaithful (R n))
  let e := orderPhasePadicLevel (L:=L) ι ψ P x B hA n
  exact Finite.of_equiv (T ⟶ T) (u.homEquiv.trans (e.homCongr e))

include shV shT in
/-- One isomorphism of the full diagrams over the dyadic integers, commuting
with all precision maps of the original weighted image and of the adic sheaf. -/
@[no_expose] def orderPhaseDiagram_dyadicTowerIso (odd : ringChar k ≠ 2) : (weighted) ≅ (adic) := by
  apply precisionTowerIso_of_epi _ _ (fun n ↦ 2^(n+1))
  · intro n
    let lifted := (liftO)
    have : PreservesFiniteColimits lifted := EndpointOrthogonality.liftModuleFiniteColimits (O) (V)
    have := (orderPhaseDiagram_scalarQuotient ι ψ L odd P (n+1)).epi
    exact inferInstanceAs (Epi ((dy).map (lifted.map ((orderTraceDiagram ι ψ L P).map
      (homOfLE (Nat.le_succ (n+1))).op))))
  · intro n
    let z := nsmul_id_comp_eq_zero (LAdicSheaf.padicTower_annihilated B (U) 2 (orderSheaf)) n
    let c := ShortComplex.mk _ _ z
    have h := c.exact_and_epi_g_iff_g_is_cokernel.mpr
      ⟨LAdicSheaf.padicTowerIsCokernel B (U) 2 (orderSheaf) n⟩
    exact ⟨h.2,z,h.1⟩
  · exact orderPhasePadic_finiteEnd (L:=L) ι ψ P x B hA
  · exact orderPhaseDiagram_dyadicLevel (L:=L) ι ψ P x B hA

include shV shT in
/-- On any scheme over the arithmetic affine chart, the inverse image of the
adic lattice tower is the coefficient restriction of the original order tower
pulled back in its native coefficient universe. -/
@[no_expose] def orderPhaseAdic_inverseImageTowerIso {Y : Scheme.{0}} (f : Y ⟶ (V)) (odd : ringChar k ≠ 2) :
    (adic) ⋙ etaleModuleInverseImage.{0,0} ℤ_[2] f ≅ Deligne.positivePrecision ⋙
      orderTraceDiagram ι ψ L P ⋙ EtaleCompactSections.arithmeticPullback f (ModuleCat.{0} (O)) ⋙
      sheafCompose Y.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O)) ⋙
      etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) Y := by
  let D := orderTraceDiagram ι ψ L P
  let scalar := algebraMap ℤ_[2] (O)
  let e := Functor.isoWhiskerLeft (D ⋙ (liftO)) (etaleModuleInverseImageRestrictScalars scalar f)
  let e' := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (liftedModuleInverseImage (O) f))
    (etaleModuleRestrictScalars scalar Y)
  exact Functor.isoWhiskerRight (orderPhaseDiagram_dyadicTowerIso (L:=L) ι ψ P x B hA odd).symm _ ≪≫
    Functor.isoWhiskerLeft Deligne.positivePrecision (e ≪≫ e')

section BaseChange

variable {T : Type} [CommRing T] [Nontrivial T] [Algebra L T] [IsNoetherian (Spec (.of T))]
  (φ : A →ₐ[L] T) (s : T) (hs : φ P = s)
local notation "target" => Spec (.of T)
local notation "baseMap" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "targetLift" => sheafCompose (target).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "targetRes" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (target)
local notation "targetTower" => Deligne.positivePrecision ⋙ orderTraceDiagram ι ψ L s ⋙ (targetLift) ⋙ (targetRes)

include hs shV shT in
/-- The inverse image of the arithmetic lattice tower along an affine change
of base agrees at all precisions with the weighted character of the pulled
back phase. The target may in particular be a chart over the algebraic closure. -/
@[no_expose] def orderPhaseAdic_geometricTowerIso (odd : ringChar k ≠ 2) :
    (adic) ⋙ etaleModuleInverseImage.{0,0} ℤ_[2] (baseMap) ≅ (targetTower) := by
  let e := orderPhaseDiagram_pullback ι ψ L φ P s hs odd
  exact orderPhaseAdic_inverseImageTowerIso (L:=L) ι ψ P x B hA (baseMap) odd ≪≫
    Functor.isoWhiskerLeft Deligne.positivePrecision (Functor.isoWhiskerRight e ((targetLift) ⋙ (targetRes)))

end BaseChange
end DimensionGrowth.BettiPhaseGraph
