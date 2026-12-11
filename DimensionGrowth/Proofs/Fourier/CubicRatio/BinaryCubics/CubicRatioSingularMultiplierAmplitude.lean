/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularMultiplier
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularLevelCompactFour
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels

/-! The upper compact amplitude of the original conic-cover phase,
at every dyadic precision and for any compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open RatioChart BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 20000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
private theorem compactRow_zero_of_small {Λ K : Type} [CommRing Λ] [Field K] [IsSepClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (J : CompactificationOf (Over.mk f)) (d : ℕ)
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
    (zero : Subsingleton (compactCohomology J.immersion M d)) :
    IsZero ((multiplierCompactDegree Λ f J (d:ℤ)).obj
      ((sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)).obj M)) := by
  let γ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))
  have : γ.IsEquivalence := isEquivalence_etaleModuleGlobalSections_of_isSepClosed.{0,0} Λ K
  have z : IsZero ((fourierCompactModuleFunctor J.immersion Λ d).obj M) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ zero
  let c := (EndpointOrthogonality.compactModuleComparison Λ K f J d).app M
  let e := (geometricCompactDegreeModuleIso Λ K f J d).app
    ((sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)).obj M)
  exact IsZero.of_full_of_faithful_of_isZero γ _
    (((ModuleCat.uliftFunctor.{1,0} Λ).map_isZero z).of_iso (c ≪≫ e).symm)

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
    (U : K) (u : U ≠ 0) (Q H : Poly K 2) (s κ : K)
    [Algebra k (Poly (ratioTorusSource U true) 2)] [IsScalarTower k K (Poly (ratioTorusSource U true) 2)]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "S" => ratioTorusSource U true
local notation "R" => Poly (S) 2
local notation "A" => CommAlgCat.of k (R)
local notation "v" => (lambda U true : S)
local notation "c" => algebraMap K (S)
local notation "lift" P:arg => MvPolynomial.map (c) P
local notation "a" => (fun _ : Fin 1 ↦ C (v) * lift (Q+C s) : Fin 1 → (R))
local notation "b" => C (v) * lift H - C ((c) κ * rho U true)
local notation "p" => multiplierSpec (multiplierGround (A) 1)
local notation "i" => multiplierSpec (multiplierZeroMap 1 (A) (a))
local notation "ground" => IsScalarTower.toAlgHom k K (R)
local notation "g" => multiplierSpec (V:=CommAlgCat.of k K) (W:=(A)) (ground)
local notation "Z" => ↥(multiplierZeroRing 1 (A) (a))
local notation "x" => multiplierLinearPhase («S»:=(A)) 1 (a) (b)
local notation "z" => DFunLike.coe (multiplierZeroMap 1 (A) (a)) (b)
variable (n : ℕ)
local notation "Λ" => characterOrderLevel ι ψ n
local notation "χ" => orderTraceCharacterLevel ι ψ k n
local notation "F" r:arg => projectMultiplierPhase (χ) (r)
local notation "row" m:arg J:arg q:arg r:arg => (multiplierCompactDegree (Λ) (m) (J) (q)).obj (F r)
variable (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (L : CompactificationOf (Over.mk (affineLineStructureMap k)))

include u odd nt B o L in
/-- The compact rows of the Artin–Schreier phase on the conic cover
vanish above degree six, uniformly in the residual phase and κ. -/
theorem singularConic_multiplierAbove [NeZero (2:K)] (hom : Q.IsHomogeneous 2) (nz : Q ≠ 0)
    (d : ℕ) (high : 6 < d)
    (X : CompactificationOf (Over.mk ((p) ≫ (g)))) (D : CompactificationOf (Over.mk ((i) ≫ (g)))) :
    IsZero (row ((p) ≫ (g)) X (d:ℤ) (x)) := by
  let q := d-2
  have hq : 4 < q := by dsimp [q]; omega
  have sum : (q:ℤ)+2 = (d:ℤ) := by dsimp [q]; omega
  obtain ⟨shift⟩ := singularConic_multiplierShift U u Q H s κ ι ψ odd nt n B o L (q:ℤ) X D
  rw [←sum]
  apply IsZero.of_iso _ shift
  let M := ArtinSchreierTwist.characterSheaf (z) (Stacks.ArtinSchreier.etale_ring k (z)) (χ)
  apply compactRow_zero_of_small _ D q M
  apply singularConic_levelCompactAbove U u Q hom nz s D.immersion D.toBase M (n:=n) _ hq
  apply coefficientAnnihilator_of_ring
  let I := Ideal.span ({(2:characterOrder ι ψ)} : Set (characterOrder ι ψ))
  let red := Ideal.Quotient.mk (I^n)
  change ((2^n:ℕ):(characterOrder ι ψ ⧸ I^n))=0
  rw [←map_natCast red,Ideal.Quotient.eq_zero_iff_mem]
  change ((2^n:ℕ):characterOrder ι ψ) ∈ (Ideal.span ({(2:characterOrder ι ψ)} : Set (characterOrder ι ψ)))^n
  rw [Ideal.span_singleton_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact Ideal.subset_span (Set.mem_singleton _)

include u odd nt B o L in
/-- If the ratio frequency is nonzero, the entire compact row on the conic
cover vanishes in degrees at least six at every dyadic precision. -/
theorem singularConic_multiplierFromSix [NeZero (2:K)] (nk : κ ≠ 0)
    (hom : Q.IsHomogeneous 2) (nz : Q ≠ 0) (d : ℕ) (high : 6 ≤ d)
    (X : CompactificationOf (Over.mk ((p) ≫ (g)))) (D : CompactificationOf (Over.mk ((i) ≫ (g)))) :
    IsZero ((multiplierCompactDegree (Λ) ((p) ≫ (g)) X (d:ℤ)).obj
      (projectMultiplierPhase (χ) (x))) := by
  cases n with
  | zero =>
    let R₀ := characterOrderLevel ι ψ 0
    have : Subsingleton R₀ := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y₀
    exact (Module.subsingleton R₀ _).elim _ _
  | succ n =>
    rcases eq_or_lt_of_le high with eq | above
    · subst d
      let Λₙ := characterOrderLevel ι ψ (n+1)
      let χₙ := orderTraceCharacterLevel ι ψ k (n+1)
      obtain ⟨shift⟩ := singularConic_multiplierShift U u Q H s κ ι ψ odd nt (n+1) B o L 4 X D
      apply IsZero.of_iso _ shift
      let M := ArtinSchreierTwist.characterSheaf (z) (Stacks.ArtinSchreier.etale_ring k (z)) χₙ
      apply compactRow_zero_of_small _ D 4 M
      let I := Ideal.span ({(a) 0} : Set (R))
      let Z₀ := (R) ⧸ I
      have baseEq : ((i) ≫ (g)) = Spec.algebraMap K Z₀ := by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        rfl
      have : CompactSpace (Over.mk ((i) ≫ (g))).left := inferInstanceAs (CompactSpace (Spec (.of Z₀)))
      have : QuasiSeparatedSpace D.space := quasiSeparatedSpace_of_quasiSeparated D.toBase
      have : QuasiCompact D.immersion := quasiCompact_of_compactSpace D.immersion
      let C₀ := TauCeti.Compactification.ofHom D.immersion D.toBase (D.obj.hom.w.trans baseEq)
      have tower (t : k) : algebraMap k Z₀ t = algebraMap K Z₀ (algebraMap k K t) := by
        change Ideal.Quotient.mk I (algebraMap k (R) t) = Ideal.Quotient.mk I (algebraMap K (R) (algebraMap k K t))
        exact congrArg (Ideal.Quotient.mk I) (IsScalarTower.algebraMap_apply k K (R) t)
      have van : IsZero ((fourierCompactModuleFunctor C₀.j Λₙ 4).obj M) :=
        singularConic_levelCompactFour U κ u nk Q H s ι ψ odd nt n tower hom nz C₀
      change Subsingleton ((fourierCompactModuleFunctor D.immersion Λₙ 4).obj M)
      exact ModuleCat.subsingleton_of_isZero van
    · exact singularConic_multiplierAbove U u Q H s κ ι ψ odd nt (n+1) B o L hom nz d above X D

end DimensionGrowth.CubicRatio
