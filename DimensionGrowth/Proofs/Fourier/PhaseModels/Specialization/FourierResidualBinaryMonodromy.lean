/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedIntegralKummerCuts
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleConstructibleStalkRank
import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierWildLattice
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.EtaleSiteStalkFinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusTwistStalk
import Mathlib.Data.Nat.Prime.Factorial

/-! Uniform finite monodromy before the Artin–Schreier twist. The
parameter scheme of the integral Kummer projection and its compact
cohomology are fixed before taking any geometric characteristic. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open scoped WithZero
open BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections EtaleSiteComparison
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Λ" => ZMod 2

/-- The first binary compact stalk before the character twist. -/
abbrev binaryCompactStalk {Y : Scheme.{0}} (x : GeometricPoint Y) (G : EtaleModules.{0,0} (Λ) Y) :=
  ((Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (Λ))).obj G

private theorem constructibleBinaryStalkBound (B : BigEtaleSite.{0}) (Y : B.Scheme)
    [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj] (H : EtaleModules.{0,0} (Λ) Y.obj)
    (hc : IsBigSiteConstructibleEtaleModule B Y (Λ) H) :
    ∃ d : ℕ, ∀ x, Finite (binaryCompactStalk x H) ∧ Nat.card (binaryCompactStalk x H) ≤ d := by
  let G := (etaleModulesToSmallEtale.{0,0} B Y (Λ)).obj H
  obtain ⟨D,bound⟩ := EtaleStalkRank.uniform B Y (Λ) G hc
  refine ⟨2^D,fun x ↦ ?_⟩
  let N := binaryCompactStalk x H
  have : Module.Finite (Λ) N := finite_sheafFiber_of_isConstructibleEtaleSiteModuleSheaf B Y (Λ) H hc x
  let E := SmallEtale.sheafEquiv B Y.obj Y.property (ModuleCat.{1} (Λ))
  let st := ((sheafEquivCompSheafFiberIso.{0,1,0} B Y (Λ) x).app (E.inverse.obj H)).symm ≪≫
    (Scheme.pointSmallEtale x.hom).sheafFiber.mapIso (E.counitIso.app H)
  have rank : Module.finrank (Λ) N ≤ D := st.toLinearEquiv.finrank_eq.symm.le.trans (bound x)
  refine ⟨(show Finite N from Module.finite_of_finite (Λ)),?_⟩
  change Nat.card N ≤ _
  rw [Module.natCard_eq_pow_finrank (K:=Λ),Nat.card_eq_fintype_card,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) rank

section Family
variable (B : BigEtaleSite.{0}) (X Y : B.Scheme) [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj]
    (π : X.obj ⟶ Y.obj) [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π]
    (J : CompactificationOf (Over.mk π)) (F : EtaleModules.{0,0} (Λ) X.obj)
    (constructible : IsBigSiteConstructibleEtaleModule B X (Λ) F)
local notation "H" i:arg => PhasePair.relativeCompactCohomology (Λ) π J F i
include constructible in
/-- The cardinality bound is simultaneous in all geometric base changes
and all degrees of compact cohomology of the fixed binary family. -/
theorem binaryCompact_allStalksBound :
    ∃ d : ℕ, ∀ (V Z : Scheme.{0}) (v : V ⟶ Y.obj) (t : Z ⟶ X.obj) (f : Z ⟶ V)
      (sq : IsPullback t f π v) (i : ℤ) (x : GeometricPoint V),
      let M := binaryCompactStalk x (PhasePair.relativeCompactCohomology (Λ) f (J.baseChange sq)
        ((etaleModuleInverseImage.{0,0} (Λ) t).obj F) i)
      Finite M ∧ Nat.card M ≤ d := by
  classical
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  let R := derivedLowerShriek.{0,0} π J (Λ)
  have cons (i : ℤ) : IsBigSiteConstructibleEtaleModule B Y (Λ) (H i) :=
    (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B (X:=X) (Y:=Y) π J (Λ)).1 K
      (fun j ↦ ⟨isConstructibleEtaleModule_homology_singleFunctor constructible j,isTorsionEtaleModule_of_finite (Λ) _ _⟩) i
  have : (R.obj K).IsGE 0 := isGE_derivedLowerShriek_obj (Λ) π J K 0
  obtain ⟨N,stop⟩ := exists_isLE_derivedLowerShriek_of_isTorsionPlus (Λ) π J
  have : (R.obj K).IsLE (0+(N:ℤ)) := (DerivedCategory.Plus.isLE_ι_obj_iff ..).mp
    (stop K (fun j ↦ isTorsionEtaleModule_of_finite (Λ) _ _) 0 inferInstance)
  choose D bound using fun i : Fin (N+1) ↦ constructibleBinaryStalkBound B Y (H (i:ℕ)) (cons i)
  let d := max 1 (Finset.univ.sup D)
  refine ⟨d,fun V Z v t f sq i x ↦ ?_⟩
  let fiber := (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (Λ))
  let e := fiber.mapIso (PhasePair.relativeCompactBaseChangeIso (Λ) J sq F i) ≪≫
    (etaleModuleStalkPullbackIso (Λ) v x.hom).app (H i)
  have lim : Finite (binaryCompactStalk (x.map v) (H i)) ∧ Nat.card (binaryCompactStalk (x.map v) (H i)) ≤ d := by
    by_cases h : 0 ≤ i ∧ i ≤ N
    · let a : Fin (N+1) := ⟨i.toNat,by omega⟩
      have val : (a.val:ℤ) = i := by dsimp [a]; omega
      rw [←val]
      obtain ⟨fin,le⟩ := bound a (x.map v)
      exact ⟨fin,le.trans ((Finset.le_sup (f:=D) (Finset.mem_univ a)).trans (le_max_right ..))⟩
    · have zero : IsZero (H i) := by
        by_cases neg : i < 0
        · exact DerivedCategory.Plus.isZero_homology_of_isGE (R.obj K) 0 i neg
        · exact DerivedCategory.Plus.isZero_homology_of_isLE (R.obj K) (0+(N:ℤ)) i (by omega)
      have : Subsingleton (binaryCompactStalk (x.map v) (H i)) := ModuleCat.subsingleton_of_isZero
        ((Scheme.pointSmallEtale (x.map v).hom).sheafFiber.map_isZero zero)
      exact ⟨inferInstance,(show Nat.card (binaryCompactStalk (x.map v) (H i)) = 1 from Nat.card_unique).le.trans (le_max_left ..)⟩
  let : Finite (binaryCompactStalk (x.map v) (H i)) := lim.1
  exact ⟨Finite.of_equiv (binaryCompactStalk (x.map v) (H i)) e.toLinearEquiv.toEquiv.symm,(Nat.card_congr e.toLinearEquiv.toEquiv).le.trans lim.2⟩
end Family

private theorem smallPermutation_eq_one {M : Type*} [Finite M] {p : ℕ} [hp : Fact p.Prime]
    (large : Nat.card M < p) (σ : Equiv.Perm M) {k : ℕ} (kill : σ^(p^k) = 1) : σ = 1 := by
  have cop := hp.out.coprime_iff_not_dvd.mpr (hp.out.dvd_factorial.not.mpr (Nat.not_le_of_lt large))
  have order := orderOf_dvd_natCard σ
  rw [Nat.card_perm] at order
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (cop.pow_left k) (orderOf_dvd_of_pow_eq_one kill) order)

/-- A discrete normalized valuation acts tamely on each finite stalk of
cardinality smaller than its residue characteristic, for every finite
field extension through which its permutation action factors. -/
theorem binaryStalk_wildKernel {M : Type*} [Finite M] {p : ℕ} [hp : Fact p.Prime]
    (large : Nat.card M < p) {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (w : Valuation E ℤᵐ⁰) (normalized : Function.Surjective w)
    [CharP (IsLocalRing.ResidueField w.valuationSubring) p] (σ : Gal(E/F) →* Equiv.Perm M) :
    ArtinSchreierInfinity.lowerGroup F w 1 ≤ σ.ker := by
  intro g hg
  obtain ⟨k,eq⟩ := lowerOne_isPGroup_of_residueChar (F:=F) (p:=p) w normalized
    (⟨g,hg⟩ : ArtinSchreierInfinity.lowerGroup F w 1)
  have killed : (σ g)^(p^k) = 1 := by rw [←map_pow,show g^(p^k)=1 from congrArg Subtype.val eq,map_one]
  exact smallPermutation_eq_one large (σ g) killed

/-- All positive absolute upper groups act trivially on a finite stalk
with open stabilizers as soon as its size is less than the residue
characteristic, at each prolongation of a normalized discrete place. -/
theorem binaryStalk_upperKernel {M : Type*} [Finite M] {p : ℕ} [Fact p.Prime]
    (large : Nat.card M < p) {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [CharP F p]
    (v : Valuation F ℤᵐ⁰) (nv : Function.Surjective v) (O : ValuationSubring Ω)
    (above : O.comap (algebraMap F Ω) = v.valuationSubring) (σ : Gal(Ω/F) →* Equiv.Perm M)
    (opens : ∀ x : M, IsOpen {g : Gal(Ω/F) | σ g x = x}) {t : ℝ} (pos : 0 < t) :
    upperAt F O t ≤ σ.ker := by
  let I := upperAt F O t
  let a := σ.comp I.subtype
  have hk : IsOpen (σ.ker : Set (Gal(Ω/F))) := by
    have eq : (σ.ker : Set (Gal(Ω/F))) = ⋂ x : M, {g | σ g x = x} := by
      ext g
      change σ g = 1 ↔ _
      rw [Set.mem_iInter]
      exact Equiv.ext_iff
    rw [eq]
    exact isOpen_iInter_of_finite opens
  have kernel : IsOpen (a.ker : Set I) := hk.preimage continuous_subtypeVal
  let U : OpenNormalSubgroup I := ⟨⟨a.ker,kernel⟩,inferInstance⟩
  have pg : IsPGroup p a.range := (upperAt_proP v nv O above pos U).of_equiv (QuotientGroup.quotientKerEquivRange a)
  intro g hg
  obtain ⟨k,killed⟩ := pg (a.rangeRestrict ⟨g,hg⟩)
  exact smallPermutation_eq_one large (σ g) (congrArg Subtype.val killed : (σ g)^(p^k) = 1)

section Cells
variable {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
    {q : ℕ} (h : Fin q → Fin (p+n+2))
local notation "j" => integralSignedGraphWeightIndex p n
local notation "T" => integralSignedCellRing s (p+n+2) a (j)
local notation "π" => integralSignedCellProjection s a (j) h
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (j) (j)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (j)).1
local notation "J" => integralProjectedCellCompactification p n s a h

/-- All stalks of the actual projected binary Kummer complex, allowing
arbitrary schemes on the base and source of a cartesian pullback. -/
def integralProjectedCell_binaryStalkBound (D : ℕ) : Prop :=
  ∀ (V Z : Scheme.{0}) (v : V ⟶ Spec (.of (Poly (IntegralPatternRing (p+n+2) b s) q)))
    (t : Z ⟶ Spec (.of (T))) (f : Z ⟶ V) (sq : IsPullback t f (π) v) (i : ℤ) (x : GeometricPoint V),
    let M := binaryCompactStalk x (PhasePair.relativeCompactCohomology (Λ) f ((J).baseChange sq)
      ((etaleModuleInverseImage.{0,0} (Λ) t).obj (finiteKummerCoefficient (u) (et) (Λ))) i)
    Finite M ∧ Nat.card M ≤ D

private theorem cellStalkBound : ∃ D : ℕ, integralProjectedCell_binaryStalkBound p n s a h D := by
  classical
  let A := Poly (IntegralPatternRing (p+n+2) b s) q
  let B := BigEtaleSite.ofSet ({Spec (.of (T)),Spec (.of A)} : Set Scheme.{0})
  have src : B.Contains (Spec (.of (T))) := BigEtaleSite.contains_ofSet _ (by simp)
  have dst : B.Contains (Spec (.of A)) := BigEtaleSite.contains_ofSet _ (by simp)
  let X := B.obj _ src
  let Y := B.obj _ dst
  let : CompactSpace Y.obj := inferInstanceAs (CompactSpace (Spec (.of A)))
  let : QuasiSeparatedSpace Y.obj := inferInstanceAs (QuasiSeparatedSpace (Spec (.of A)))
  let : Nontrivial (T) := integralSignedCell_nontrivial s (p+n+2) a (j)
  have lfp : LocallyOfFinitePresentation (π) := integralSignedCellProjection_finitePresentation s a (j) h
  obtain ⟨two,unit⟩ := integralSignedCell_units s (p+n+2) a (j)
  let G := finiteKummerCoefficient (u) (et) (Λ)
  have cons : IsBigSiteConstructibleEtaleModule B X (Λ) G := by
    apply isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant
    apply (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B X (Λ) G).2
    apply Deligne.liftedModule_finiteTypeLocallyConstant
    exact (KummerSign.signSheaf_isLocallyLine (R:=Λ) (u) (et) unit two).mono
      (fun _ ⟨e⟩ ↦ Module.Finite.equiv e.symm.toLinearEquiv)
  exact binaryCompact_allStalksBound B X Y (π) (J) G cons
end Cells

/-- The bound depends only on the complexity and retained-coordinate
format. It precedes the ground field, coefficient specialization,
geometric stalk, degree and chosen cell, including on the bad boundary. -/
theorem boundedPhase_binaryStalksBound (b extra : ℕ)
    (coords : ∀ p n : ℕ, Fin (p+extra) → Fin (p+n+2)) :
    ∃ D : ℕ, ∀ p n : ℕ, p+n ≤ b → ∀ (s : IntegralPatternFormat (signedGraphFormatBudget b))
      (a : Finset (Fin s.1.val)), integralProjectedCell_binaryStalkBound p n s a (coords p n) D := by
  classical
  let I := Fin (b+1) × Fin (b+1) × ((s : IntegralPatternFormat (signedGraphFormatBudget b)) × Finset (Fin s.1.val))
  choose D bound using fun j : I ↦ cellStalkBound j.1 j.2.1 j.2.2.1 j.2.2.2 (coords j.1 j.2.1)
  refine ⟨Finset.univ.sup D,fun p n dims s a V Z v t f sq i x ↦ ?_⟩
  let j : I := (⟨p,by omega⟩,⟨n,by omega⟩,⟨s,a⟩)
  obtain ⟨fin,lim⟩ := bound j V Z v t f sq i x
  exact ⟨fin,lim.trans (Finset.le_sup (f:=D) (Finset.mem_univ j))⟩

end DimensionGrowth.Fourier
