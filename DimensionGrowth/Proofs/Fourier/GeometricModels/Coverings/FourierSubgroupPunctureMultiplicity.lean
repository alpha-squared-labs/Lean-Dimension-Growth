/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierBranchStalkSquare
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPunctureFibre

/-! The actual stalk square at each labelled puncture computes its geometric
different and ramification index on the corresponding fixed-field valuation. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField Pointwise
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine EtaleCompactSections
open FixedSquareEllipticOpen Stacks.AlgebraicGeometry.ProjPolyChart Stacks.EtaleCohomology Stacks.Curves
open CurveRamification Stacks.DiscreteValuationRing.Ramification
attribute [local instance] MvPolynomial.gradedAlgebra CurveReduction.ring CurveReduction.localRing
  CurveReduction.coefficients CurveReduction.residueFinite CurveReduction.residueCharacteristic
  CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
  (B : SubgroupPermutationCover D C H)
local notation "F₀" => RatFunc (Alg k)
local notation "M" => IntermediateField.fixedField H
local notation "Y" => binaryProjectiveLine (Alg k)
local instance : ConnectedSpace B.cover.left := B.connected
local instance : ConnectedSpace ((𝟭 Scheme).obj B.cover.left) := B.connected
local instance : Nonempty B.cover.left := B.connected.toNonempty
local instance : IsIntegral (Y) := lineIntegral (Alg k)
local instance : IsProper (projToSpecCoeff (Alg k) 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff _ _
local instance : Smooth (projToSpecCoeff (Alg k) 1) := smooth_projToSpecCoeff _ _
local instance : IsCurve (Alg k) (projToSpecCoeff (Alg k) 1) := { topologicalKrullDim_eq_one := lineDimension _ }
variable (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)
local instance : IsIntegral Z.Vb := Z.isCurve.toIsVariety.toIsIntegral
local instance : IsDominant Z.fb := CoverCompactification.dominant_of_etale_cover D.u B.cover.hom Z
local instance : Z.Vb.IsSeparated := ⟨by rw [← terminal.comp_from Z.q]; infer_instance⟩
local notation "z₀" p:arg => (D.boundary p).val
local notation "W₀" p:arg => (C.w p).valuationSubring
local notation "G" => Gal(C.N/(F₀))


local notation "orb" p:arg => Quotient (MulAction.orbitRel ((W₀ p).decompositionSubgroup (F₀)) ((G) ⧸ H))
local notation "O" p:arg => (parameterPlace (Subtype.val p)).valuationSubring
local notation "W" p:arg t:arg => (cosetOrbitsEquivValuationExtensions (W₀ p) H t).val

include D in
theorem SubgroupPermutationCover.branchPlaceRestriction (p : P) (t : orb p) :
    (W p t).comap (algebraMap (F₀) (M)) = O p := by
  rw [(cosetOrbitsEquivValuationExtensions (W₀ p) H t).property,← C.above p,
    ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq,D.above p]

/-- The actual field inclusion restricted to the original place and its
specified orbit in the fixed field. -/
@[expose] def branchValuationMap (p : P) (t : orb p) : (O p) →+* (W p t) :=
  (algebraMap (F₀) (M)).restrict (O p) (W p t) fun _ h ↦ ValuationSubring.mem_comap.mp
    ((SubgroupPermutationCover.branchPlaceRestriction D C H p t).symm ▸ h)

/-- Simultaneous comparisons of all stalk maps with the labelled integer
ring maps. Each geometric multiplicity and index is computed on its actual
fixed-field branch, including fibres with several distinct branches. -/
theorem SubgroupPermutationCover.punctureStalkMultiplicities :
    ∃ e : Z.Vb.functionField ≃+* (M),
      (∀ a : (Y).functionField, e (Z.fb.functionFieldMap.hom a) =
        algebraMap (F₀) (M) (primeParameterFunctionFieldEquiv (Alg k) a)) ∧
      ∀ p : P, ∃ b : {x : Z.Vb // Z.fb x = z₀ p} ≃ (orb p), ∀ x,
        let U := W p (b x)
        let i := branchValuationMap D C H p (b x)
        letI := i.toAlgebra
        ∃ a : (Y).presheaf.stalk (Z.fb x.val) ≃+* (O p),
        ∃ u : Z.Vb.presheaf.stalk x.val ≃+* U,
          (∀ r, (a r : (F₀)) = primeParameterFunctionFieldEquiv (Alg k)
              (algebraMap ((Y).presheaf.stalk (Z.fb x.val)) (Y).functionField r)) ∧
          (∀ s, (u s : (M)) = e (algebraMap (Z.Vb.presheaf.stalk x.val) Z.Vb.functionField s)) ∧
          (∀ r, u (Z.fb.stalkMap x.val r) = i (a r)) ∧
          ∃ _fin : Module.Finite U Ω[U⁄(O p)],
            differentMultiplicity Z.fb x.val = (Module.length U (U ⧸ fittingIdeal (R:=U) («M» := Ω[U⁄(O p)]) 0)).toNat ∧
            index Z.fb x.val = ramificationIdx (O p) U := by
  obtain ⟨e,he,hb⟩ := B.punctureBranches D C H Z
  refine ⟨e,he,fun p ↦ ?_⟩
  obtain ⟨b,cb⟩ := hb p
  refine ⟨b,fun x ↦ ?_⟩
  let U := W p (b x)
  let i := branchValuationMap D C H p (b x)
  let := i.toAlgebra
  let := B.punctureStalkDVR D C H Z p x.val x.property
  have hy : IsDiscreteValuationRing ((Y).presheaf.stalk (Z.fb x.val)) := by
    rw [x.property]
    exact downstairsDVR D p
  have hb₀ : stalkFunctionValuation (Y) (Z.fb x.val) = (O p).comap (primeParameterFunctionFieldEquiv (Alg k)).toRingHom :=
    congrArg Valuation.valuationSubring (coordinatePoint_normalizedValuation (Alg k) p.val (Z.fb x.val) x.property)
  have hu₀ : stalkFunctionValuation Z.Vb x.val = U.comap e.toRingHom := by
    ext v
    change v ∈ stalkFunctionValuation Z.Vb x.val ↔ e v ∈ U
    rw [show U = _ from cb x]
    rw [ValuationSubring.mem_comap,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,e.symm_apply_apply]
  obtain ⟨a,ha⟩ := exists_stalkRingEquiv_of_comap (Z.fb x.val) (primeParameterFunctionFieldEquiv (Alg k)) (O p) hb₀
  obtain ⟨u,hu⟩ := exists_stalkRingEquiv_of_comap x.val e U hu₀
  have square (r) : u (Z.fb.stalkMap x.val r) = i (a r) := by
    apply Subtype.ext
    change (u _ : (M)) = algebraMap (F₀) (M) (a r : (F₀))
    rw [hu,ha,←Z.fb.functionFieldMap_algebraMap_stalk,he]
  exact ⟨a,u,ha,hu,square,branchStalkSquare_multiplicities Z.fb x.val a u square⟩

end DimensionGrowth.Fourier
