/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierStratumPolynomialTests
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionStrata
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzConstructibleLineStrata
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.SmoothIrreducibleStratification
/-! Geometric coordinate strata of the full signed direct image, simultaneous
in the additive character, precision, degree and bounded polynomial substitutions. -/
@[expose] public noncomputable section
open TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients CurveMarkedIdeal
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (Y : B.Scheme) [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj]
  (π : Spec (.of A) ⟶ Y.obj) [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π]
  (j : CompactificationOf (Over.mk π))
local notation "R" ψ:arg n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "H" ψ:arg n:arg i:arg => signedOrderCompactCohomology u et r B Y π j ι ψ n i

/-- One smooth irreducible stratification of a fixed geometric incidence
works for every character of the ground field and every integer degree at
every positive precision. This includes the entire closed filtration. -/
theorem signedOrder_allCharactersStratification (hA : B.Contains (Spec (.of A))) (unit : IsUnit u)
    (odd : ringChar k≠2) {K : Type} [Field K] [PerfectField K] (base : Y.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType base] [NoetherianSpace Y.obj] :
    ∃ s : ConstructibleStratification B Y ⊤, (∀ a,IrreducibleSpace (s.piece a).obj) ∧
      (∀ a,Smooth (B.inclusion.map (s.inclusion a) ≫ base)) ∧ Nonempty s.ClosedFiltration ∧
      ∀ (ψ : AddChar k ℂ) a n i, IsFiniteTypeLocallyConstant (R ψ n) (s.piece a).obj.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} (R ψ n) (B.inclusion.map (s.inclusion a))).obj (H ψ n i)) := by
  classical
  choose t ht using fun ψ : AddChar k ℂ ↦ signedOrder_allPrecisionsStratification ι ψ u et r B Y π j hA unit odd
  let e := Fintype.equivFin (AddChar k ℂ)
  obtain ⟨v,refineChar⟩ := ConstructibleStratification.exists_refines_forall (fun i ↦ t (e.symm i))
  obtain ⟨s,refineV,irr,sm,fil⟩ := ConstructibleStratification.exists_refines_irreducibleSpace_smooth_closedFiltration
    B Y base v
  refine ⟨s,irr,sm,fil,fun ψ a n i ↦ ?_⟩
  obtain ⟨b,g,_,fac⟩ := refineV a
  have hit : v.Refines (t ψ) := by simpa only [Equiv.symm_apply_apply] using refineChar (e ψ)
  obtain ⟨c,h,_,fac'⟩ := hit b
  have eq := (congrArg (fun f ↦ g ≫ f) fac').trans fac
  rw [←eq,←Category.assoc,Functor.map_comp]
  exact isFiniteTypeLocallyConstant_congr _ (R ψ n)
    (etaleModuleInverseImageCompObjIso (R ψ n) (B.inclusion.map (g ≫ h)) _ _).symm
    (Katz.finiteTypeLisse_inverseImage (B.inclusion.map (g ≫ h)) _ _ (ht ψ c n i))

variable {R₀ : Type} [CommRing R₀] [IsNoetherianRing R₀] (mem : B.Contains (Spec (.of R₀)))
local notation "Y₀" => B.obj (Spec (.of R₀)) mem
variable (f : Spec (.of A) ⟶ Spec (.of R₀)) [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    (J : CompactificationOf (Over.mk f))
local notation "C" ψ:arg n:arg i:arg => signedOrderCompactCohomology u et r B (Y₀) f J ι ψ n i

/-- The number and complexity of all coordinate strata are bounded before
choosing the specialization field or any of the polynomial coefficients.
Their smooth irreducible total-space models carry all signed direct images. -/
theorem signedOrder_boundedParameterStrata (hA : B.Contains (Spec (.of A))) (unit : IsUnit u)
    (odd : ringChar k≠2) {K : Type} [Field K] [PerfectField K] (base : Spec (.of R₀) ⟶ Spec (.of K))
    [LocallyOfFiniteType base] (p : ℕ) (w : R₀ → ℕ) :
    ∃ (N : ℕ) (s : ConstructibleStratification B (Y₀) ⊤),s.n ≤ N ∧ (∀ a,IrreducibleSpace (s.piece a).obj) ∧
      (∀ (L : Type) [Field L] (φ : R₀ →+* Poly L p), (∀ a,(φ a).totalDegree≤w a) →
        (∀ a,complexity {z : Vec L p | PrimeSpectrum.comap φ (parameterPoint (MvPolynomial.aeval z)) ∈
          Set.range (B.inclusion.map (s.inclusion a)).base} N) ∧
        ∀ z : Vec L p, ∃! a, PrimeSpectrum.comap φ (parameterPoint (MvPolynomial.aeval z)) ∈
          Set.range (B.inclusion.map (s.inclusion a)).base) ∧
      ∀ (ψ : AddChar k ℂ) a n i,IsFiniteTypeLocallyConstant (R ψ n) (s.piece a).obj.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} (R ψ n) (B.inclusion.map (s.inclusion a))).obj (C ψ n i)) := by
  classical
  obtain ⟨s,irr,_,_,hc⟩ := signedOrder_allCharactersStratification ι u et r B (Y₀) f J hA unit odd base
  let S (a : Fin s.n) : Set (PrimeSpectrum R₀) := Set.range (B.inclusion.map (s.inclusion a)).base
  have cons (a : Fin s.n) : Topology.IsConstructible (S a) := by
    have := s.isImmersion a
    exact AlgebraicGeometry.isConstructible_of_isLocallyClosed (B.inclusion.map (s.inclusion a)).isLocallyClosed_range
  choose b bs using fun a ↦ constructible_polynomialTests p (S a) (cons a) w
  refine ⟨s.n+Finset.univ.sup b,s,Nat.le_add_right ..,irr,fun L _ φ cap ↦ ⟨fun a ↦ (bs a L φ cap).enlarge
    ((Finset.le_sup (f:=b) (Finset.mem_univ a)).trans (Nat.le_add_left ..)),fun z ↦ ?_⟩,hc⟩
  let x := PrimeSpectrum.comap φ (parameterPoint (MvPolynomial.aeval z))
  obtain ⟨a,on⟩ : ∃ a,x ∈ S a := Set.mem_iUnion.mp (s.covers ▸ Set.mem_univ x)
  exact ⟨a,on,fun b hb ↦ by_contra (fun ne ↦ Set.disjoint_left.mp (s.pairwise_disjoint b a ne) hb on)⟩

end DimensionGrowth.Fourier
