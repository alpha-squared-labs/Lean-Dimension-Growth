/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutWeightTransport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialSupportRows
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryPowers

/-! For the actual canonical support selector on a polynomial unit chart,
every eigenvalue in compact degree i has integral Weil weight at most i.
Affine closed intersections and empty complements are included recursively. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Deligne
open scoped ZeroObject
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P Q : Poly F n) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^q) (hp : 2 ≠ p)
local notation "Λ" => Integral k
local notation "chartRing" I:arg => Localization.Away (Ideal.Quotient.mk I Q)
local notation "X" I:arg => Spec (.of (chartRing I))
local notation "up" I:arg => sheafCompose (X I).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "g" I:arg => localizedPolynomialMap I Q
local notation "cls" I:arg => principalPolynomialClass I Q
local notation "chart" I:arg => Spec.map (CommRingCat.ofHom (g I))
local notation "π" I:arg => Spec.algebraMap F (chartRing I)

local instance polynomialUnitKAlgebra (I : Ideal (Poly F n)) : Algebra k (chartRing I) :=
  ((algebraMap F (chartRing I)).comp (algebraMap k F)).toAlgebra

local instance polynomialUnitFAlgebra (I : Ideal (Poly F n)) : Algebra F (chartRing I) := boundaryChartAwayAlgebra I Q

local instance polynomialUnitFinitelyGenerated (I : Ideal (Poly F n)) : Algebra.FiniteType F (chartRing I) :=
  Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance

def polynomialChartSignedTower (I : Ideal (Poly F n)) [Nontrivial (chartRing I)] :=
  signedTower (k:=k) ((cls I) P) ((cls I) Q) (cover_finiteEtale ((cls I) Q) (polynomialUnitClass I Q)
    (show IsUnit (2 : chartRing I) from by simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (chartRing I)))).1

local notation "T" I:arg => polynomialChartSignedTower (k:=k) P Q odd I
local notation "L" a:arg I:arg => ((polynomialSupportTree a).pull (chart I)).selector (Λ)
local notation "φ" f:arg J:arg i:arg => compactSupportSheafFrobenius (Λ) f J (Alg F) p q card i

include hp in
theorem polynomialSupportTree_weights (rows : List (Ideal (Poly F n) × Bool)) (I : Ideal (Poly F n)) [Nontrivial (chartRing I)]
    (f : (X I) ⟶ Spec (.of F)) (base : f = π I) (J : CompactificationOf (Over.mk f)) (i : ℤ) :
    hasWeightsAt ι ψ (Functor.whiskerLeft (((T I) ⋙ (L rows I)) ⋙ (up I)) (φ f J i)) (Fintype.card F) i := by
  induction rows generalizing I with
  | nil =>
    exact cutZero_weights ι ψ (Ω:=Alg F) f J p q card (T I) 0 (isZero_zero _) _ i
  | cons row tail ih =>
    subst f
    rcases row with ⟨G,takeOpen⟩
    let N := I ⊔ G
    let h := boundaryQuotientMap I N le_sup_left Q
    let z := Spec.map (CommRingCat.ofHom h)
    let O := (chart I) ⁻¹ᵁ equationExterior (RingHom.id _) G
    let e := constructibleBoundaryFunctor (R:=Λ) O
    let a := etaleModuleOpenRestriction O.ι (Λ) ⋙ extensionByZero O.ι (Λ)
    let W := (polynomialSupportTree tail).pull (chart I)
    have complement : Set.range O.ι.base = (Set.range z.base)ᶜ := polynomialSupportRow_complement I G Q
    have fac (b : F) : h (algebraMap F (chartRing I) b) = algebraMap F (chartRing N) b :=
      boundaryQuotientMap_class I N le_sup_left Q (MvPolynomial.C b)
    have fz : z ≫ (π I) = (π N) := by
      rw [show z = Spec.map (CommRingCat.ofHom h) from rfl,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fac))
    have ksc (v : k) : h (algebraMap k (chartRing I) v) = algebraMap k (chartRing N) v := fac (algebraMap k F v)
    have twoI : IsUnit (2:chartRing I) := by simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (chartRing I))
    have twoF : IsUnit (2:Alg F) := by
      have oddF : ringChar F ≠ 2 := (ringChar.eq F p) ▸ hp.symm
      simpa only [map_ofNat] using (Ring.two_ne_zero oddF).isUnit.map (algebraMap F (Alg F))
    have ambient := affineSignedChart_weights ι ψ ((cls I) P) ((cls I) Q) (polynomialUnitClass I Q) twoI odd p q card hp (π I) rfl J i
    have decideBoundary (full : O = ⊤) : IsZero (W.selector (Λ) ⋙ e) := cutBoundary_empty (k:=k) (W.selector (Λ)) O full
    let Wleft := (if takeOpen then OpenClosedCut.retain else OpenClosedCut.discard : OpenClosedCut (X I))
    have split : (polynomialSupportTree ((G,takeOpen)::tail)).pull (chart I) = .branch O Wleft W := by
      cases takeOpen <;> rfl
    rw [split]
    change hasWeightsAt ι ψ (Functor.whiskerLeft (((T I) ⋙ constructiblePairFunctor (Wleft.selector (Λ) ⋙ a) (W.selector (Λ) ⋙ e)) ⋙ (up I))
      (φ (π I) J i)) _ i
    apply cutPair_weights
    · cases takeOpen with
      | false =>
        have ha : a.Additive := by
          have x := (extensionByZeroAdjunction (R:=Λ) O.ι).left_adjoint_additive
          have y := (etaleModuleOpenRestriction O.ι (Λ)).additive_of_preserves_binary_products
          infer_instance
        let Sh := ModSheaf (X I) (Λ)
        let H := (Functor.whiskeringRight Sh Sh Sh).obj a
        exact cutZero_weights ι ψ (Ω:=Alg F) (π I) J p q card (T I) _ (H.map_isZero (isZero_zero _)) _ i
      | true =>
        rcases subsingleton_or_nontrivial (chartRing N) with nil|non
        · have : IsEmpty (X N) := inferInstanceAs (IsEmpty (PrimeSpectrum (chartRing N)))
          have full : O=⊤ := by apply SetLike.coe_injective; rw [← Scheme.Opens.range_ι,complement,Set.range_eq_empty,Set.compl_empty]; rfl
          exact weights_fullOpen ι ψ (Ω:=Alg F) (π I) J p q card O (T I) full _ i ambient
        · apply weights_smallOpen ι ψ (Ω:=Alg F) (π I) J p q card O (T I)
          exact affineSignedOpenChart_weights ι ψ ((cls I) P) ((cls I) Q) (polynomialUnitClass I Q) twoI odd p q card hp h ksc J O fz complement twoF i
    · rcases subsingleton_or_nontrivial (chartRing N) with nil|non
      · have : IsEmpty (X N) := inferInstanceAs (IsEmpty (PrimeSpectrum (chartRing N)))
        have full : O=⊤ := by apply SetLike.coe_injective; rw [← Scheme.Opens.range_ι,complement,Set.range_eq_empty,Set.compl_empty]; rfl
        exact cutZero_weights ι ψ (Ω:=Alg F) (π I) J p q card (T I) _ (decideBoundary full) _ i
      · have : IsNoetherianRing (chartRing N) := Algebra.FiniteType.isNoetherianRing F (chartRing N)
        have : IsNoetherian (X N) := isNoetherian_Spec.mpr inferInstance
        let c := signedTower_baseChange (k:=k) h ksc ((cls I) P) ((cls I) Q) ((cls N) P) ((cls N) Q)
          (boundaryQuotientMap_class I N le_sup_left Q P) (boundaryQuotientMap_class I N le_sup_left Q Q)
          (cover_finiteEtale ((cls I) Q) (polynomialUnitClass I Q) twoI).1
          (cover_finiteEtale ((cls N) Q) (polynomialUnitClass N Q) (by simpa only [map_ofNat] using twoI.map h)).1
        apply weights_closedSubtree ι ψ (Ω:=Alg F) (π I) J p q card O z complement (T I) (T N) c W _ i
        have wt := ih N (z ≫ (π I)) fz (J.restrictClosed z)
        have tree : W.pull z = (polynomialSupportTree tail).pull (chart N) := by unfold W; rw [OpenClosedCut.pull_comp,polynomialSupportRow_fac I G Q]
        rw [tree]
        exact wt

end DimensionGrowth.Deligne
