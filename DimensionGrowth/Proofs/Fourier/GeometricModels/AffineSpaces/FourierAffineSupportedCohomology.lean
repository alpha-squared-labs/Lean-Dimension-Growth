/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleBinaryCurveSupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSurfaceBound

/-! The affine closed-support argument for fixed exponents. The bound on the
closed affine supports is preserved when passing to their filtered union. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleNearbyCycles Stacks.EtaleCohomology
attribute [local instance high] Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology
attribute [local instance] HasExt.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}} [IsAffine X]
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

include f in
/-- For sheaves of a fixed exponent, vanishing above degree d on affine schemes
of dimension at most r implies the same bound for a sheaf supported in dimension
at most r on any affine scheme of finite type over the same field. -/
theorem fourierAffineSupported_moduleBound (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (m r d q : ℕ)
    (ann : m • 𝟙 G = 0) (supp : supportDimLE G r) (high : d < q)
    (bound : ∀ {Y : Scheme.{0}} [IsAffine Y] (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType g],
      topologicalKrullDim Y ≤ r → FourierAnnihilatorBound Y m d) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian G) q) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  let L := sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  let F := L.obj (underlyingAbelian G)
  have annF : m • 𝟙 F = 0 := coefficientAnnihilator_map L
    (coefficientAnnihilator_map (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) ann)
  let E := Scheme.trdegLESet K f r
  have incl : smallEtaleSupport F ⊆ E := fun {x} hx ↦ trdeg_le_of_mem_liftedSupport f G r supp x hx
  obtain ⟨I, _, _, D, ι, ⟨hc⟩, mono, closed⟩ :=
    exists_isFilteredColimit_isClosed_support_smallEtale E (Scheme.stableUnderSpecialization_trdegLESet K f r)
      F ((smallEtaleSupport_subset_iff F E).mp incl)
  suffices Subsingleton (Sheaf.H.{1} F q) from
    (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian G) q).injective.subsingleton
  apply subsingleton_sheafH_of_isColimit hc q
  intro t
  obtain ⟨W, hW, sub, outside⟩ := closed t
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨W,hW⟩ : TopologicalSpace.Closeds X)
  let i := J.subschemeι
  have image : Set.range i = W := by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsIso ((smallEtaleAdjunctionAb i).unit.app (D.obj t)) :=
    isIso_smallEtaleAdjunctionAb_unit_app_of_isZero_stalk i _ (fun s hs ↦ outside s (by rwa [image] at hs))
  have : IsAffine J.subscheme := isAffine_of_isAffineHom i
  have dim : topologicalKrullDim J.subscheme ≤ r := by
    rw [topologicalKrullDim_eq_iSup_trdeg_residueField K J.subscheme (i ≫ f)]
    refine iSup_le fun z ↦ ?_
    have hz : i z.val ∈ E := sub (image ▸ ⟨z.val,rfl⟩)
    simp only [E, Scheme.trdegLESet, Set.mem_ofPred_eq] at hz
    rw [trdeg_residueField_of_surjectiveOnStalks K f i z.val] at hz
    exact_mod_cast Cardinal.toENat_le_natCast.2 hz
  have : Mono (ι.app t) := mono t
  have annD : m • 𝟙 (D.obj t) = 0 := by
    let v : D.obj t ⟶ F := ι.app t
    have : Mono v := mono t
    apply (cancel_mono v).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,zero_comp]
    simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using congrArg (v ≫ ·) annF
  have : (smallEtalePullbackAb i).Additive := (smallEtaleAdjunctionAb i).left_adjoint_additive
  let H := (smallEtalePullbackAb i).obj (D.obj t)
  have hH := bound (i ≫ f) dim H
    (coefficientAnnihilator_map (smallEtalePullbackAb i) annD) q high
  have push := (Equiv.ofBijective _ (etaleCohomologyDirectImageMap_bijective.{0,0,1} i H q)).subsingleton_congr.2 hH
  have zero := (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).mp push
  apply (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).mpr
  exact zero.of_iso (((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{1}).rightDerived q).mapIso
    (asIso ((smallEtaleAdjunctionAb i).unit.app (D.obj t))))


include f in
/-- On an affine scheme over a separably closed field of characteristic
different from two, binary-power sheaves supported on curves vanish above one. -/
theorem fourierAffineSupported_curveBound [IsSepClosed K] [NeZero (2 : K)]
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (a q : ℕ)
    (ann : 2^a • 𝟙 G = 0) (supp : supportDimLE G 1) (high : 1 < q) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian G) q) :=
  fourierAffineSupported_moduleBound f G (2^a) 1 1 q ann supp high
    (fun g _ h ↦ fourierSeparableAffineCurve_binaryPowerBound g h a)

include f in
/-- A module sheaf of fixed exponent supported on dimension-zero points of
an affine scheme over a separably closed field has no positive cohomology. -/
theorem fourierAffineSupported_pointBound [IsSepClosed K]
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (m q : ℕ)
    (ann : m • 𝟙 G = 0) (supp : supportDimLE G 0) (high : 0 < q) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian G) q) := by
  apply fourierAffineSupported_moduleBound f G m 0 0 q ann supp high
  intro Y _ g _ dim H _ n hn
  have : IsFinite g := isFinite_of_finiteType_of_topologicalKrullDim_le_zero K g (by simpa using dim)
  cases n with
  | zero => omega
  | succ t => exact fourierClosedFinite_positive g H t

/-- On affine (d+1)-space a zero generic stalk puts every nonzero stalk on a
closed subset of dimension at most d, including for nonconstructible sheaves. -/
theorem fourierAffineCoordinates_support_of_genericZero (K : Type) [Field K] (d : ℕ)
    (G : Sheaf (Spec (.of (MvPolynomial (Fin (d+1)) K))).smallEtaleTopology (ModuleCat.{0} R))
    (zero : IsZero ((Scheme.pointSmallEtale (geometricPoint (genericPoint (Spec (.of (MvPolynomial (Fin (d+1)) K)))))).sheafFiber.obj G)) :
    supportDimLE G d := by
  intro x nonzero
  let A := MvPolynomial (Fin (d+1)) K
  have nz : x.asIdeal ≠ ⊥ := by
    intro eq
    have e : x = genericPoint (Spec (.of A)) := (PrimeSpectrum.ext eq).trans (genericPoint_eq_bot_of_affine (.of A)).symm
    exact nonzero (e.symm ▸ zero)
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have im : Set.range i = closure ({x} : Set (Spec (.of A))) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk x.asIdeal)) = closure ({x} : Set (PrimeSpectrum A))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,PrimeSpectrum.closure_singleton]
  refine ⟨d,?_,le_rfl⟩
  rw [← im, ← i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact fourierAffineQuotient_dimension d x.asIdeal nz

omit [IsAffine X] in
/-- The zero-dimensional support condition follows if every nonclosed point
has zero geometric stalk. -/
theorem fourierSupport_of_nonclosedZero (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (zero : ∀ x : X, ¬ IsClosed ({x} : Set X) → IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G)) :
    supportDimLE G 0 := by
  intro x nonzero
  have closed : IsClosed ({x} : Set X) := by_contra fun h ↦ nonzero (zero x h)
  refine ⟨0,?_,le_rfl⟩
  change topologicalKrullDim (closure ({x} : Set X)) ≤ 0
  rw [closed.closure_eq]
  exact topologicalKrullDim_zero_of_discreteTopology _

end DimensionGrowth
