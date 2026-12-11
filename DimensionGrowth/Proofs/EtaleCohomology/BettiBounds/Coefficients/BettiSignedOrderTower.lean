/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderCharacterSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderRepresentation

/-! At all positive precisions the original signed order system agrees with
the integral lattice in the signed arithmetic representation. The comparison
is natural for all transitions and survives affine geometric base change. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale MonoidalCategory
open Stacks.EtaleCohomology Stacks.GroupCohomology Stacks.ArtinSchreier
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients ArtinSchreierTwist.SchemeMonodromy
open EtaleLinearHom EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] characterOrder characterCoefficientField twoAdicLift
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules hasSheafify_etaleModules_fourierKernel
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Q" n:arg => characterOrderLevel ι ψ (n+1)
local notation "Z" n:arg => ZMod (2^(n+1))
local notation "I" => Ideal.span ({(2:(O))} : Set (O))

variable {L A : Type} [Field L] [Fintype L] [Algebra k L] [CommRing A] [Algebra L A]
  [ConnectedSpace (Spec (.of A))] [Nontrivial A] (P u : A) (hu : IsUnit u) (two : IsUnit (2:A))
  (eu : Algebra.Etale A (KummerSign.Cover u)) (x : GeometricPoint (Spec (.of A)))
local notation "ch" n:arg => orderTraceCharacterLevel ι ψ L (n+1)
local notation "lift₀" => fibreLift (k:=L) P x
local notation "θ" n:arg => signedFiniteCharacter u hu two P (ch n) x
local notation "hθ" n:arg => signedFiniteCharacter_openKer u hu two P (ch n) x
local notation "M" n:arg => characterContinuousModule (Q n) (θ n) (hθ n)
local notation "σ" => signedOrderRepresentation (L:=L) ι ψ P u hu two x
local notation "cont" => signedOrderRepresentation_continuous (L:=L) ι ψ P u hu two x
local notation "H" n:arg => levelModule.{1,1} (σ) (cont) (n+1)
local notation "res" n:arg => orderLevelResidueMap ι ψ n
local notation "G" => EtaleFundamentalGroup (Spec (.of A)) x

theorem signedOrderFiniteCharacter_value (n : ℕ) (g : (G)) :
    ((θ n) g : (Q n)) = Ideal.Quotient.mk ((I)^(n+1)) (signedOrderMonodromy (L:=L) ι ψ P u hu two x g) := by
  change _ * (((squareRootSign u hu two x g : ℤ) : (Q n))) =
    Ideal.Quotient.mk _ ((orderPhaseMonodromy (L:=L) ι ψ P x g : (O)) * ((squareRootSign u hu two x g : ℤ) : (O)))
  rw [map_mul,map_intCast]
  rfl

def signedOrderCharacterLevelModuleIso (n : ℕ) :
    finiteTypeContinuousModuleRestrictScalars (res n) (M n) ≅ (H n) := by
  let N := finiteTypeContinuousModuleRestrictScalars (res n) (M n)
  let e : N.obj.obj.obj.V ≃+ (H n).obj.obj.obj.V :=
    AddEquiv.ulift.trans ((orderResidueCoordinates ι ψ n).trans AddEquiv.ulift.symm)
  let b : N.obj.obj.obj.V ≃ₗ[Z n] (H n).obj.obj.obj.V :=
    { e with map_smul' := ZMod.map_smul e.toAddMonoidHom }
  refine finiteTypeContinuousModuleIsoOfLinearEquiv (Z n) b ?_
  intro g v
  apply ULift.ext
  change orderResidueCoordinates ι ψ n (((θ n) g : (Q n)) * v.down) = _
  rw [signedOrderFiniteCharacter_value (L:=L) ι ψ P u hu two x]
  exact signedOrderResidueCoordinates_action (L:=L) ι ψ P u hu two x n g v.down

variable (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
local notation "V" => Spec (.of A)
local notation "U" => B.obj (V) hA
local notation "et" => (ArtinSchreierTwist.finiteEtale_fibre L A P).1
local notation "F" n:arg => ArtinSchreierTwist.characterSheaf P (et) (ch n)
local notation "up" n:arg => sheafCompose (V).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Q n))
local notation "q" n:arg => Ideal.Quotient.mk ((I)^(n+1))
local notation "lineO" => KummerSign.signSheaf u eu (O)
local notation "lineQ" n:arg => (extendCoeff (V) (q n)).obj (lineO)
local notation "rF" n:arg => (etaleModuleRestrictScalars (res n) (V)).obj ((up n).obj ((F n) ⊗ (lineQ n)))

theorem signedOrderWeightedSheaf_levelIso [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] (n : ℕ) :
    Nonempty ((rF n) ≅ (lisseEtaleSheaf B (U) x (Z n)).obj (H n)) := by
  obtain ⟨e⟩ := signedTensorSheafIso (q n) u hu two eu P (ch n) x B hA
  exact ⟨(etaleModuleRestrictScalars (res n) (V)).mapIso e ≪≫
    lisseEtaleSheafRestrictScalarsModuleIso B (U) x (res n) (M n) ≪≫
      (lisseEtaleSheaf B (U) x (Z n)).mapIso (signedOrderCharacterLevelModuleIso (L:=L) ι ψ P u hu two x n)⟩

open Opposite CategoryTheory.Limits CategoryTheory.LAdicTower CategoryTheory.Abelian
local notation "π" n:arg => PadicInt.toZModPow (p:=2) (n+1)
local notation "liftO" => sheafCompose (V).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "dy" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (V)
local notation "R" n:arg => etaleModuleRestrictScalars (π n) (V)
variable [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
variable [shV : ∀ (n : ℕ) (T : B.Scheme) (W : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over W) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2^(n+1))))]
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "orderSheaf" => signedOrderAdicSheaf (L:=L) ι ψ P u hu two x B hA
local notation "weighted" => Deligne.positivePrecision ⋙ orderTraceDiagram ι ψ L P ⋙ (liftO) ⋙ tensorRight ((liftO).obj (lineO)) ⋙ (dy)
local notation "adic" => LAdicSheaf.padicTower B (U) 2 (orderSheaf)

private def signedOrderPadicLevel (n : ℕ) :
    (R n).obj ((lisseEtaleSheaf B (U) x (Z n)).obj (H n)) ≅ (adic).obj (op n) :=
  (sheafEquivRestrictScalarsIso B (U).obj (U).property (π n)).app ((orderSheaf).level n)

omit shV shT in
theorem signedOrderDiagram_dyadicLevel (n : ℕ) : Nonempty ((weighted).obj (op n) ≅ (adic).obj (op n)) := by
  let original := (up n).obj ((F n) ⊗ (lineQ n))
  let r := (q n).comp (algebraMap ℤ_[2] (O))
  let e := (etaleModuleRestrictScalarsComp (algebraMap ℤ_[2] (O)) (q n) r rfl (V)).app original
  let e' := (etaleModuleRestrictScalarsComp (π n) (res n) r (orderLevelResidueMap_comp ι ψ n).symm (V)).app original
  obtain ⟨c⟩ := signedOrderWeightedSheaf_levelIso (L:=L) ι ψ P u hu two eu x B hA n
  let p := Fourier.residualCoefficientTensorIso (q n) (V) (F n) (lineO)
  let p' := ((liftedTensorCoefficientRight (O) (lineO)).app ((orderTraceDiagram ι ψ L P).obj (op (n+1)))).symm ≪≫ (liftO).mapIso p
  exact ⟨(dy).mapIso p' ≪≫ e ≪≫ e'.symm ≪≫ (R n).mapIso c ≪≫ signedOrderPadicLevel (L:=L) ι ψ P u hu two x B hA n⟩

omit shV shT [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] in
private theorem signedOrderPadic_finiteEnd (n : ℕ) :
    Finite ((adic).obj (op n) ⟶ (adic).obj (op n)) := by
  let T := (H n)
  let Lr := lisseEtaleSheaf B (U) x (Z n)
  have : Finite (ToType T.obj.obj.obj.V) := (moduleCat_isFG_iff_finite (Z n) _).mp T.property
  have : Finite (T ⟶ T) := Finite.of_injective
    (fun f : T ⟶ T ↦ (fun v : T.obj.obj.obj.V ↦ f.hom.hom.hom.hom.hom v))
    (fun _ _ eq ↦ finiteTypeContinuousModule_hom_ext_apply (congrFun eq))
  have : (R n).Full := full_etaleModuleRestrictScalars_of_surjective (V) (ZMod.ringHom_surjective (π n))
  have : (R n).Faithful := inferInstanceAs (sheafCompose (V).smallEtaleTopology (ModuleCat.restrictScalars.{1} (π n))).Faithful
  let embedding := (Functor.FullyFaithful.ofFullyFaithful Lr).comp (Functor.FullyFaithful.ofFullyFaithful (R n))
  let e := signedOrderPadicLevel (L:=L) ι ψ P u hu two x B hA n
  exact Finite.of_equiv (T ⟶ T) (embedding.homEquiv.trans (e.homCongr e))

include shV shT in
/-- One isomorphism of the full diagrams over the dyadic integers, commuting
with all precision maps of the original weighted image and of the adic sheaf. -/
@[no_expose] def signedOrderDiagram_dyadicTowerIso (odd : ringChar k ≠ 2) : (weighted) ≅ (adic) := by
  apply precisionTowerIso_of_epi _ _ (fun n ↦ 2^(n+1))
  · intro n
    let lifted := (liftO)
    have : PreservesFiniteColimits lifted := EndpointOrthogonality.liftModuleFiniteColimits (O) (V)
    let twist := tensorRight (lifted.obj (lineO))
    have free := liftedLine_locallyFree (O) (lineO) (KummerSign.signSheaf_isLocallyLine u eu hu two)
    have : PreservesFiniteColimits twist :=
      (additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith _ free).2.2
    have := (orderPhaseDiagram_scalarQuotient ι ψ L odd P (n+1)).epi
    exact inferInstanceAs (Epi ((dy).map (twist.map (lifted.map ((orderTraceDiagram ι ψ L P).map
      (homOfLE (Nat.le_succ (n+1))).op)))))
  · intro n
    let z := nsmul_id_comp_eq_zero (LAdicSheaf.padicTower_annihilated B (U) 2 (orderSheaf)) n
    let c := ShortComplex.mk _ _ z
    have h := c.exact_and_epi_g_iff_g_is_cokernel.mpr
      ⟨LAdicSheaf.padicTowerIsCokernel B (U) 2 (orderSheaf) n⟩
    exact ⟨h.2,z,h.1⟩
  · exact signedOrderPadic_finiteEnd (L:=L) ι ψ P u hu two x B hA
  · exact signedOrderDiagram_dyadicLevel (L:=L) ι ψ P u hu two eu x B hA

section BaseChange
variable {T : Type} [CommRing T] [Nontrivial T] [Algebra L T] [IsNoetherian (Spec (.of T))]
  (φ : A →ₐ[L] T) (s v : T) (hs : φ P = s) (hv : φ u = v) (ev : Algebra.Etale T (KummerSign.Cover v))
local notation "target" => Spec (.of T)
local notation "baseMap" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "targetLift" => sheafCompose (target).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "targetRes" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (target)
local notation "targetLine" => KummerSign.signSheaf v ev (O)
local notation "targetTower" => Deligne.positivePrecision ⋙ orderTraceDiagram ι ψ L s ⋙ (targetLift) ⋙
  tensorRight ((targetLift).obj (targetLine)) ⋙ (targetRes)

include hs hv shV shT in
/-- The geometric inverse image agrees with the tensor by the Kummer line
over the original character order on the target chart, in every precision. -/
@[no_expose] def signedOrderAdic_geometricTowerIso (odd : ringChar k ≠ 2) :
    (adic) ⋙ etaleModuleInverseImage.{0,0} ℤ_[2] (baseMap) ≅ (targetTower) := by
  let D := orderTraceDiagram ι ψ L P
  let W := D ⋙ tensorCoefficientRight (lineO)
  let scalar := algebraMap ℤ_[2] (O)
  let pb := etaleModuleInverseImage.{0,0} ℤ_[2] (baseMap)
  let a := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (liftedTensorCoefficientRight (O) (lineO)).symm) ((dy) ⋙ pb)
  let e := Functor.isoWhiskerLeft (W ⋙ (liftO)) (etaleModuleInverseImageRestrictScalars scalar (baseMap))
  let e' := Functor.isoWhiskerRight (Functor.isoWhiskerLeft W (liftedModuleInverseImage (O) (baseMap))) (targetRes)
  let twist := signedOrderPhaseDiagram_pullback ι ψ L φ P s hs odd u v hv eu ev
  let e'' := Functor.isoWhiskerRight twist ((targetLift) ⋙ (targetRes))
  let b := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (orderTraceDiagram ι ψ L s)
    (liftedTensorCoefficientRight (O) (targetLine))) (targetRes)
  exact Functor.isoWhiskerRight (signedOrderDiagram_dyadicTowerIso (L:=L) ι ψ P u hu two eu x B hA odd).symm pb ≪≫
    Functor.isoWhiskerLeft Deligne.positivePrecision (a ≪≫ e ≪≫ e' ≪≫ e'' ≪≫ b)

end BaseChange
end DimensionGrowth.BettiPhaseGraph
