/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCharacterOrder
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiEquationMultiplier
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiDerivedCoordinateRanks

/-! Split the trace character over its two-adic order from the permutation
sheaves of the additive cover, with the original coefficient reductions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist EtaleLinearHom BettiPhaseGraph EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L]
    {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A)
local notation "baseScheme" => Spec (.of A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "J" => Ideal.span ({(2 : O)} : Set (O))
local notation "q" n:arg => Ideal.Quotient.mk ((J)^n)
local notation "res" n:arg => restrictCoeff (baseScheme) (q n)
local notation "red" h:arg => Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := (J)) h)
local notation "et" => (finiteEtale_fibre L A r).1
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ L n
local notation "Λₙ" n:arg => characterOrderLevel ι ψ n
local notation "C" => orderTraceDiagram ι ψ L r

/-- Sections on the actual additive cover with coefficients in the successive
quotients of the character order, restricted back to this same order. -/
def orderPermutationDiagram : ℕᵒᵖ ⥤ ModSheaf (baseScheme) (O) :=
  Functor.ofOpSequence (X := fun n ↦ (res n).obj (permutationSheaf r (et) (Λₙ n)))
    fun n ↦ restrictTriangleMap (red n.le_succ) (changeDeckPermutationSheaf (red n.le_succ) r (et))
      (q (n+1)) (q n) (RingHom.ext fun _ ↦ rfl)

variable (odd : ringChar k ≠ 2)
local notation "unit" n:arg => orderTraceLevel_cardUnit ι ψ L n odd
local notation "splitAt" n:arg => normalizedCharacterRetract r (et) (χ n) (unit n)
local notation "P" => orderPermutationDiagram ι ψ L r

/-- The inclusions and normalized trace maps at all precisions constitute a
retract of towers on the same base scheme. -/
def orderCharacterTowerRetract : Retract (C) (P) := by
  let incl : (C) ⟶ (P) := NatTrans.ofOpSequence (fun n ↦ (res n).map (splitAt n).i) (by
    intro n
    simp only [orderTraceDiagram,orderPermutationDiagram,Functor.ofOpSequence_map_homOfLE_succ]
    have h := characterReduction_inclusion (red n.le_succ) r (et) (χ (n+1)) (χ n) (fun _ ↦ rfl)
      (unit (n+1)) (unit n)
    apply Sheaf.hom_ext
    ext W x
    exact (ConcreteCategory.congr_hom (congrArg
      (fun u : characterSheaf r (et) (χ (n+1)) ⟶ _ ↦ u.hom.app W) h) x).symm)
  let proj : (P) ⟶ (C) := NatTrans.ofOpSequence (fun n ↦ (res n).map (splitAt n).r) (by
    intro n
    simp only [orderTraceDiagram,orderPermutationDiagram,Functor.ofOpSequence_map_homOfLE_succ]
    have h := characterReduction_projection (red n.le_succ) r (et) (χ (n+1)) (χ n) (fun _ ↦ rfl)
      (unit (n+1)) (unit n)
    apply Sheaf.hom_ext
    ext W x
    exact (ConcreteCategory.congr_hom (congrArg
      (fun u : permutationSheaf r (et) (Λₙ (n+1)) ⟶ _ ↦ u.hom.app W) h) x).symm)
  refine ⟨incl,proj,?_⟩
  apply NatTrans.ext
  funext n
  change (res n.unop).map (splitAt n.unop).i ≫ (res n.unop).map (splitAt n.unop).r = 𝟙 _
  exact ((res n.unop).map_comp _ _).symm.trans
    (((res n.unop).congr_map (splitAt n.unop).retract).trans ((res n.unop).map_id _))

/-- At precision n the projector is the normalized character sum of the
deck translations. This description also holds at the zero quotient. -/
theorem orderCharacterTower_projector (n : ℕ) :
    let s := orderCharacterTowerRetract ι ψ L r odd
    (s.r ≫ s.i).app ⟨n⟩ = (res n).map
      ((presheafToSheaf (baseScheme).smallEtaleTopology (ModuleCat.{0} (Λₙ n))).map
        ((↑((unit n).unit⁻¹) : Λₙ n) • normEnd r (et) (χ n))) := by
  let sh := presheafToSheaf (baseScheme).smallEtaleTopology (ModuleCat.{0} (Λₙ n))
  let N := normEnd r (et) (χ n)
  let c : Λₙ n := ↑((unit n).unit⁻¹)
  change (res n).map (sh.map (c • factorThruImage N)) ≫ (res n).map (sh.map (image.ι N)) =
    (res n).map (sh.map (c • N))
  rw [← Functor.map_comp,← Functor.map_comp,Linear.smul_comp,image.fac]

open Stacks.EtaleCohomology
attribute [local instance] HasDerivedCategory.standard
local instance {Λ : Type} [CommRing Λ] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} Λ) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R := Λ)).has_limits_of_shape ℕᵒᵖ
variable {F : Type} [Field F] {f : Spec (.of A) ⟶ Spec (.of F)} (j : TauCeti.Compactification f) (i : ℕ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "Sh" => ModSheaf (baseScheme) (O)

/-- Compact realization, taken over the fraction field after the inverse
limit of the absolute derived compact cohomology of the chosen sheaves. -/
def orderCompactRealization (j : TauCeti.Compactification f) (i : ℕ) :
    (ℕᵒᵖ ⥤ Sh) ⥤ ModuleCat.{1} (Kχ) :=
  (Functor.whiskeringRight ℕᵒᵖ (Sh) (ModuleCat.{1} (O))).obj
    (EndpointOrthogonality.liftedSingle (O) (baseScheme) ⋙ compactlySupportedCohomologyGroup.{0,0} F f
      (EndpointOrthogonality.stacksCompactification j) (O) (i : ℤ)) ⋙ lim ⋙
    ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)

/-- Any coefficient functor, in particular tensoring with the quadratic
sign on the unit chart, transports both arrows and their projector. -/
@[no_expose] def orderCompactCharacterRetract (twist : (Sh) ⥤ (Sh)) :
    Retract ((orderCompactRealization ι ψ j i).obj ((C) ⋙ twist))
      ((orderCompactRealization ι ψ j i).obj ((P) ⋙ twist)) :=
  ((orderCharacterTowerRetract ι ψ L r odd).map ((Functor.whiskeringRight _ _ _).obj twist)).map
    (orderCompactRealization ι ψ j i)

theorem derivedOrderRank_eq_projectorImage (twist : (Sh) ⥤ (Sh)) :
    derivedOrderSystemRank ι ψ j i ((C) ⋙ twist) =
      let s := orderCompactCharacterRetract ι ψ L r odd j i twist
      Module.finrank (Kχ) (LinearMap.range (s.r ≫ s.i).hom) := by
  let s := orderCompactCharacterRetract ι ψ L r odd j i twist
  change Module.finrank (Kχ) ((orderCompactRealization ι ψ j i).obj ((C) ⋙ twist)) = Module.finrank (Kχ) (LinearMap.range (s.i.hom.comp s.r.hom))
  have onto := (ModuleCat.epi_iff_surjective s.r).mp inferInstance
  rw [LinearMap.range_comp_of_range_eq_top s.i.hom (LinearMap.range_eq_top.mpr onto)]
  exact (LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective s.i).mp inferInstance)).symm

omit [Nontrivial A] in
private theorem orderCompactRealization_additive : (orderCompactRealization ι ψ j i).Additive := by
  let H := EndpointOrthogonality.liftedSingle (O) (baseScheme) ⋙
    compactlySupportedCohomologyGroup.{0,0} F f (EndpointOrthogonality.stacksCompactification j) (O) (i : ℤ)
  have : H.Additive := Functor.additive_of_iso (EndpointOrthogonality.compactModuleComparison (O) F f (EndpointOrthogonality.stacksCompactification j) i)
  let limO : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ ModuleCat.{1} (O) := lim
  let : PreservesBinaryBiproducts limO := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let : limO.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let E := ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
  let : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (orderToCharacterField ι ψ)).isLeftAdjoint
  let : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
  change ((Functor.whiskeringRight _ _ _).obj H ⋙ limO ⋙ E).Additive
  infer_instance

variable (u : A) (etU : Algebra.Etale A (KummerSign.Cover u))
local notation "signLine" => KummerSign.signSheaf u etU (O)
local notation "quadPerm" => KummerSign.permutationSheaf u etU (O)
local notation "realize" => orderCompactRealization ι ψ j i

/-- On a permutation tower carrying both covers, the quadratic sign splits
after the inverse limit and passage to the finite field of values. -/
@[no_expose] def orderCompactSignRetract (D : ℕᵒᵖ ⥤ Sh) :
    Retract ((realize).obj (D ⋙ tensorCoefficientRight (signLine)))
      ((realize).obj (D ⋙ tensorCoefficientRight (quadPerm))) := by
  let H := KummerSign.tensorDiagram D ⋙ (realize)
  have := orderCompactRealization_additive ι ψ j i
  have : H.Additive := inferInstanceAs (KummerSign.tensorDiagram D ⋙ (realize)).Additive
  refine { i := H.map (KummerSign.inclusion u etU (O))
           r := (2 : Kχ)⁻¹ • H.map (KummerSign.transfer u etU (O))
           retract := ?_ }
  change H.map _ ≫ ((2 : Kχ)⁻¹ • H.map _) = 𝟙 _
  rw [Linear.comp_smul,← H.map_comp,KummerSign.inclusion_transfer,H.map_add,H.map_id,← two_smul (Kχ),smul_smul]
  simp

omit [Nontrivial A] in
/-- On the compact permutation group the quadratic projector is exactly
one half of the identity minus the covering involution. -/
theorem orderCompactSign_projector (D : ℕᵒᵖ ⥤ Sh) :
    let s := orderCompactSignRetract ι ψ j i u etU D
    let H := KummerSign.tensorDiagram D ⋙ (realize)
    let d := (presheafToSheaf (baseScheme).smallEtaleTopology (ModuleCat.{0} (O))).map
      ((freeSections (O) (baseScheme)).map (KummerSign.deck u etU))
    s.r ≫ s.i = (2 : Kχ)⁻¹ • (𝟙 _ - H.map d) := by
  let H := KummerSign.tensorDiagram D ⋙ (realize)
  have := orderCompactRealization_additive ι ψ j i
  have : H.Additive := inferInstanceAs (KummerSign.tensorDiagram D ⋙ (realize)).Additive
  let sh := presheafToSheaf (baseScheme).smallEtaleTopology (ModuleCat.{0} (O))
  let d := (freeSections (O) (baseScheme)).map (KummerSign.deck u etU)
  have factor : KummerSign.transfer u etU (O) ≫ KummerSign.inclusion u etU (O) = 𝟙 _ - sh.map d := by
    change sh.map (factorThruImage _) ≫ sh.map (image.ι _) = _
    rw [← sh.map_comp,image.fac]
    change sh.map (𝟙 _ - d) = _
    rw [sh.map_sub,sh.map_id]
  change ((2 : Kχ)⁻¹ • H.map (KummerSign.transfer u etU (O))) ≫ H.map (KummerSign.inclusion u etU (O)) = _
  rw [Linear.smul_comp,← H.map_comp,factor,H.map_sub,H.map_id]

/-- The full signed compact group over the order field is the image of
the joint additive and quadratic projector on the two permutation factors. -/
@[no_expose] def orderCompactSignedCharacterRetract :
    Retract ((realize).obj ((C) ⋙ tensorCoefficientRight (signLine)))
      ((realize).obj ((P) ⋙ tensorCoefficientRight (quadPerm))) :=
  (orderCompactCharacterRetract ι ψ L r odd j i (tensorCoefficientRight (signLine))).trans
    (orderCompactSignRetract ι ψ j i u etU (P))

theorem signedDerivedOrderRank_eq_jointProjectorImage :
    derivedOrderSystemRank ι ψ j i ((C) ⋙ tensorCoefficientRight (signLine)) =
      let s := orderCompactSignedCharacterRetract ι ψ L r odd j i u etU
      Module.finrank (Kχ) (LinearMap.range (s.r ≫ s.i).hom) := by
  let s := orderCompactSignedCharacterRetract ι ψ L r odd j i u etU
  change Module.finrank (Kχ) ((realize).obj ((C) ⋙ tensorCoefficientRight (signLine))) =
    Module.finrank (Kχ) (LinearMap.range (s.i.hom.comp s.r.hom))
  have onto := (ModuleCat.epi_iff_surjective s.r).mp inferInstance
  rw [LinearMap.range_comp_of_range_eq_top s.i.hom (LinearMap.range_eq_top.mpr onto)]
  exact (LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective s.i).mp inferInstance)).symm

end DimensionGrowth.Deligne
