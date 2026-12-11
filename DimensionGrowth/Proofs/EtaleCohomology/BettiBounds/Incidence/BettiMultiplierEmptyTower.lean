/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierSignedTower

/-! If the equations have no common zero, the actual order-linear
compact diagram vanishes, including locally free twists. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EllipticArtinSchreier Stacks.ArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "single" d:arg => DerivedCategory.Plus.singleFunctor _ d
local notation "Mod" R:arg X:arg => EtaleModules.{0,0} R X

private theorem emptyPhaseSite_zero (R : Type) [CommRing R] (X : Scheme.{0}) [IsEmpty X] (G : Mod R X) : IsZero G := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  have cover : ⊥ ∈ X.smallEtaleTopology U.unop := not_not.mp fun h ↦
    ((EtaleCompactSections.bot_not_cover_iff U.unop).mp h).elim (fun w ↦ isEmptyElim (show X from U.unop.hom w))
  exact (G.isTerminalOfBotCover U.unop cover).hom_ext _ _

/-- The empty-scheme branch is equivalent to the equations generating
the unit ideal in the actual parameter algebra. -/
theorem multiplierZeroRing_subsingleton_iff (L : Type) [CommRing L] (S : CommAlgCat.{0} L)
    (r : ℕ) (a : Fin r → S) :
    Subsingleton ↥(multiplierZeroRing r S a) ↔ Ideal.span (Set.range a) = ⊤ := by
  let e := multiplierZeroEquiv S r a
  constructor
  · intro h
    exact Ideal.Quotient.subsingleton_iff.mp e.injective.subsingleton
  · intro h
    have := Ideal.Quotient.subsingleton_iff.mpr h
    exact e.surjective.subsingleton

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (S : CommAlgCat.{0} L) (r : ℕ) (a : Fin r → S) (b : S)
local notation "O" => ↥(characterOrder ι ψ)
local notation "A" => ↥(multiplierRing S r)
local notation "Z" => ↥(multiplierZeroRing r S a)
local notation "P" => multiplierLinearPhase r a b
local notation "X" => Spec (CommRingCat.of (A))
local notation "Y" => Spec (CommRingCat.of S)
local notation "π" => multiplierSpec (multiplierGround S r)
local notation "i" => multiplierSpec (multiplierZeroMap r S a)
local notation "liftMod" T:arg => sheafCompose (Spec (CommRingCat.of T)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "Tₓ" => (orderTraceDiagram ι ψ L (P) ⋙ liftMod (A))

include B o j₀ odd nt in
/-- Vanishing over an empty common zero scheme in every relative degree
and at every precision, as a diagram. -/
theorem multiplierOrderRelative_empty [Nontrivial (A)] [Subsingleton (Z)]
    (j : CompactificationOf (Over.mk (π))) (d : ℕ) : IsZero ((Tₓ) ⋙ lowerShriekHomology (O) (π) j d) := by
  apply ((Tₓ) ⋙ lowerShriekHomology (O) (π) j d).isZero_iff.mpr
  intro u
  let n := u.unop
  let R := characterOrderLevel ι ψ n
  let q := Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^n)
  let χ := orderTraceCharacterLevel ι ψ L n
  let G := 𝟙_ (Mod R (Y))
  let F := projectMultiplierPhase χ (P)
  let H := DerivedCategory.Plus.homologyFunctor (Mod R (Y)) (d:ℤ)
  let M := (etaleModuleInverseImage.{0,0} R (multiplierConstantMap (F := L) (P))).obj
    (affineLineArtinSchreierSheaf L R χ B o)
  obtain ⟨phase⟩ := multiplierPhaseCharacterIso χ B o (P) (Stacks.ArtinSchreier.etale_ring L (P))
  let src := phase ≪≫ (λ_ M).symm ≪≫ ((Functor.Monoidal.εIso (etaleModuleInverseImage.{0,0} R (π))) ⊗ᵢ Iso.refl M)
  obtain ⟨e⟩ := multiplierSystem_fromClosed ι ψ L n B o j₀ odd nt S r a b G
    (isLocallyFreeEtaleModule_tensorUnit R _) j
  have h : IsEmpty (Spec (.of (Z))) := inferInstanceAs (IsEmpty (PrimeSpectrum (Z)))
  let c := (lowerShriekHomologyIsoSingle R (π) j d).app F ≪≫
    (multiplierCompactDegree R (π) j d).mapIso src ≪≫ H.mapIso e
  let I := etaleModuleDirectImage.{0,0} R (i)
  have z : IsZero ((lowerShriekHomology R (π) j d).obj F) :=
    (H.map_isZero ((single (2*(r:ℤ))).map_isZero (I.map_isZero (emptyPhaseSite_zero R _ _)))).of_iso c
  exact ((etaleModuleRestrictScalars q (Y)).map_isZero z).of_iso ((lowerShriekHomologyRestrictScalarsIso q (π) j d).app F)

include B o j₀ odd nt in
/-- All absolute compact groups vanish simultaneously on a multiplier phase
with empty common zero locus, for any locally free twist from the parameter. -/
theorem projectMultiplierAbsoluteTower_empty [Nontrivial (A)] [Subsingleton (Z)]
    {W : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W] (g : (Y) ⟶ W) [IsSeparated g] [LocallyOfFiniteType g]
    (j : CompactificationOf (Over.mk ((π) ≫ g))) (jz : CompactificationOf (Over.mk ((i) ≫ g))) (d : ℤ) (N : Mod (O) (Y)) (free : IsLocallyFreeEtaleModule (O) N) :
    IsZero (((Tₓ) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (π)).obj N)) ⋙
      multiplierCompactDegree (O) ((π) ≫ g) j d) := by
  have : IsClosedImmersion (i) := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  have : LocallyOfFiniteType (π) := multiplierGroundSpec_finiteType r S
  have : QuasiCompact (π) := quasiCompact_of_compactSpace _
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  have : QuasiCompact ((i) ≫ g) := quasiCompact_of_compactSpace _
  let jp : CompactificationOf (Over.mk (π)) := Nonempty.some IsCofiltered.nonempty
  let jg : CompactificationOf (Over.mk g) := Nonempty.some IsCofiltered.nonempty
  have : IsEmpty (Spec (.of (Z))) := inferInstanceAs (IsEmpty (PrimeSpectrum (Z)))
  let V := (Functor.const ℕᵒᵖ).obj (𝟙_ (Mod (O) (Spec (.of (Z)))))
  let I := etaleModuleDirectImage.{0,0} (O) (i)
  have empty := multiplierOrderRelative_empty ι ψ L B o j₀ odd nt S r a b jp
  have vanish : IsZero (V ⋙ I) := (V ⋙ I).isZero_iff.mpr (fun n ↦ I.map_isZero (emptyPhaseSite_zero (O) _ _))
  let rel := multiplierDerivedTowerOfTop (O) (π) jp (Tₓ) 0 (V ⋙ I) ((empty 0).iso vanish)
    (fun n _ v ↦ ((Tₓ) ⋙ lowerShriekHomology (O) (π) jp n).isZero_iff.mp (empty n) v)
  let tw := multiplierRelativeTowerTensor (O) (π) jp (i) (Tₓ) V 0 N free rel
  let F := tensorRight ((etaleModuleInverseImage.{0,0} (O) (π)).obj N)
  let G := tensorRight ((etaleModuleInverseImage.{0,0} (O) (i)).obj N)
  have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage (π) N free
  have := hf.1
  have := hf.2.2
  have := (additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage (i) N free).1
  have : PreservesFiniteColimits (liftMod (A)) := liftModuleFiniteColimits (O) _
  have : (liftMod (A)).Additive := ⟨by intros; rfl⟩
  have ht (n : ℕᵒᵖ) := torsionSingle_of_scalarReduction (scalarQuotient_map (scalarQuotient_map
    (orderPhaseDiagram_scalarQuotient ι ψ L odd (P) n.unop) (liftMod (A))) F) (pow_pos (by decide) _) 0
  have hz (n : ℕᵒᵖ) : IsZero ((V ⋙ G).obj n) := G.map_isZero (emptyPhaseSite_zero (O) _ _)
  have hv (n : ℕᵒᵖ) : isTorsionPlus.{0,0} (O) _ ((single (0:ℤ)).obj ((V ⋙ G).obj n)) := fun z ↦
    isTorsionEtaleModule_of_isZero _ _ ((DerivedCategory.Plus.homologyFunctor _ z).map_isZero
      ((single (0:ℤ)).map_isZero (hz n)))
  let e := multiplierAbsoluteTowerOfClosed (O) (π) (i) g jp jg j jz ((Tₓ) ⋙ F) (V ⋙ G) 0 d ht hv tw
  rw [add_zero] at e
  have : (multiplierCompactDegree (O) ((i) ≫ g) jz d).PreservesZeroMorphisms := by
    unfold multiplierCompactDegree
    infer_instance
  exact (((V ⋙ G) ⋙ multiplierCompactDegree (O) ((i) ≫ g) jz d).isZero_iff.mpr (fun n ↦ (multiplierCompactDegree (O) ((i) ≫ g) jz d).map_isZero (hz n))).of_iso e

include B o j₀ odd nt in
/-- A unit multiplier coefficient annihilates the relative compact tower.
Over a field this covers every nonconstant affine linear phase. -/
theorem multiplierOrderRelative_of_unitCoefficient [Nontrivial (A)]
    (v : Fin r) (hv : IsUnit (a v)) (j : CompactificationOf (Over.mk (π))) (d : ℕ) :
    IsZero ((Tₓ) ⋙ lowerShriekHomology (O) (π) j d) := by
  have : Subsingleton (Z) := (multiplierZeroRing_subsingleton_iff L S r a).mpr
    ((Ideal.span (Set.range a)).eq_top_of_isUnit_mem (Ideal.subset_span (Set.mem_range_self v)) hv)
  exact multiplierOrderRelative_empty ι ψ L B o j₀ odd nt S r a b j d

end DimensionGrowth.BettiPhaseGraph
