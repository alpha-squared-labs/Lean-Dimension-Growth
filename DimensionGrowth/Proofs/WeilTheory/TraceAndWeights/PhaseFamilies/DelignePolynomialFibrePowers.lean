/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineOpenPowers
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialSupportRows
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryPowers

/-! An alternating power trace along the actual support selector satisfies the
same open-complement and closed-subtree recursion as finite-field point counts. -/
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

local instance powerPolynomialUnitKAlgebra (I : Ideal (Poly F n)) : Algebra k (chartRing I) :=
  ((algebraMap F (chartRing I)).comp (algebraMap k F)).toAlgebra

local instance powerPolynomialUnitFAlgebra (I : Ideal (Poly F n)) : Algebra F (chartRing I) := boundaryChartAwayAlgebra I Q

local instance powerPolynomialUnitFinitelyGenerated (I : Ideal (Poly F n)) : Algebra.FiniteType F (chartRing I) :=
  Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance

local notation "tower" I:arg => polynomialChartSignedTower (k:=k) P Q odd I
local notation "ft" f:arg J:arg i:arg => compactSupportSheafFrobenius (Λ) f J (Alg F) p q card i
local notation "cp" D:arg f:arg J:arg i:arg => compactFrobeniusRoots ι ψ (Functor.whiskerLeft (D ⋙ sheafCompose _ (ModuleCat.uliftFunctor.{1,0} (Λ))) (ft f J (i:ℤ)))
local notation "selector" I:arg a:arg => ((polynomialSupportTree a).pull (chart I)).selector (Λ)
local notation "row" => Ideal (Poly F n) × Bool

private theorem signedTower_classes {S : Type} [CommRing S] [Algebra k S] [Nontrivial S] {r u r' u' : S}
    (hr : r = r') (hu : u = u') (et : Algebra.Etale S (Cover u)) (et' : Algebra.Etale S (Cover u')) :
    signedTower (k:=k) r u et = signedTower (k:=k) r' u' et' := by
  subst r'
  subst u'
  rfl

def supportRowTrace (v : Ideal (Poly F n) → ℂ) : Ideal (Poly F n) → List (row) → ℂ
  | _, [] => 0
  | I, (G,b)::t => (if b then v I - v (I⊔G) else 0) + supportRowTrace v (I⊔G) t

variable (m : ℕ) (v : Ideal (Poly F n) → ℂ) (empty : ∀ (I : Ideal (Poly F n)), Subsingleton (Localization.Away (Ideal.Quotient.mk I Q)) → v I = 0)
omit [Fintype F] in
include empty in
theorem supportRowTrace_empty (I : Ideal (Poly F n)) (nil : Subsingleton (chartRing I)) (rows : List (row)) :
    supportRowTrace v I rows = 0 := by
  induction rows generalizing I with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨G,b⟩
    have nilN : Subsingleton (chartRing (I⊔G)) := not_nontrivial_iff_subsingleton.mp (fun non ↦
      not_nontrivial_iff_subsingleton.mpr nil ((boundaryQuotientMap I (I⊔G) le_sup_left Q).domain_nontrivial))
    simp [supportRowTrace,empty I nil,empty _ nilN,ih _ nilN]

include empty hp in
theorem polynomialSupportTree_powerTrace
    (affine : ∀ (I : Ideal (Poly F n)) [Nontrivial (chartRing I)] (f : (X I) ⟶ Spec (.of F)) (_base : f = π I)
      (J : CompactificationOf (Over.mk f)), alternatingRootPowers n m (fun i ↦ cp (tower I) f J i) = v I)
    (rows : List (Ideal (Poly F n) × Bool)) (I : Ideal (Poly F n)) [Nontrivial (chartRing I)]
    (f : (X I) ⟶ Spec (.of F)) (base : f = π I) (J : CompactificationOf (Over.mk f)) :
    alternatingRootPowers n m (fun i ↦ cp ((tower I) ⋙ (selector I rows)) f J i) = supportRowTrace v I rows := by
  induction rows generalizing I with
  | nil =>
    have h (i : ℕ) : (cp ((tower I) ⋙ (selector I [])) f J i) = 0 :=
      compactFrobeniusRoots_zero ι ψ (Ω:=Alg F) f J p q card (tower I) 0 (isZero_zero _) (i:ℤ)
    simp_rw [h]
    exact alternatingRootPowers_zero n m
  | cons row0 tail ih =>
    subst f
    rcases row0 with ⟨G,takeOpen⟩
    let N := I ⊔ G
    let h := boundaryQuotientMap I N le_sup_left Q
    let z := Spec.map (CommRingCat.ofHom h)
    let O := (chart I) ⁻¹ᵁ equationExterior (RingHom.id _) G
    let e := constructibleBoundaryFunctor (R:=Λ) O
    let a := etaleModuleOpenRestriction O.ι (Λ) ⋙ extensionByZero O.ι (Λ)
    let W := (polynomialSupportTree tail).pull (chart I)
    let Wleft := (if takeOpen then OpenClosedCut.retain else OpenClosedCut.discard : OpenClosedCut (X I))
    let L := Wleft.selector (Λ) ⋙ a
    let B := W.selector (Λ) ⋙ e
    have split : (polynomialSupportTree ((G,takeOpen)::tail)).pull (chart I) = .branch O Wleft W := by cases takeOpen <;> rfl
    have pair (i : ℕ) : (cp ((tower I) ⋙ (selector I ((G,takeOpen)::tail))) (π I) J i) =
        (cp ((tower I) ⋙ L) (π I) J i) + (cp ((tower I) ⋙ B) (π I) J i) := by
      have wt := polynomialSupportTree_weights P Q ι ψ odd p q card hp ((G,takeOpen)::tail) I (π I) rfl J (i:ℤ)
      rw [split] at wt ⊢
      exact compactFrobeniusRoots_pair_of_finite ι ψ (Ω:=Alg F) (π I) J p q card (tower I) L B _ (i:ℤ) wt
    simp_rw [pair]
    rw [alternatingRootPowers_add,supportRowTrace]
    have complement : Set.range O.ι.base = (Set.range z.base)ᶜ := polynomialSupportRow_complement I G Q
    have fac (b : F) : h (algebraMap F (chartRing I) b) = algebraMap F (chartRing N) b :=
      boundaryQuotientMap_class I N le_sup_left Q (MvPolynomial.C b)
    have fz : z ≫ (π I) = (π N) := by
      rw [show z = Spec.map (CommRingCat.ofHom h) from rfl,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fac))
    have ksc (c : k) : h (algebraMap k (chartRing I) c) = algebraMap k (chartRing N) c := fac (algebraMap k F c)
    have twoI : IsUnit (2:chartRing I) := by simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (chartRing I))
    have fullOfEmpty (nil : Subsingleton (chartRing N)) : O = ⊤ := by
      have : IsEmpty (X N) := inferInstanceAs (IsEmpty (PrimeSpectrum (chartRing N)))
      apply SetLike.coe_injective
      rw [← Scheme.Opens.range_ι,complement,Set.range_eq_empty,Set.compl_empty]
      rfl
    apply congrArg₂ (· + ·)
    · cases takeOpen with
      | false =>
        have ha : a.Additive := by
          have x := (extensionByZeroAdjunction (R:=Λ) O.ι).left_adjoint_additive
          have y := (etaleModuleOpenRestriction O.ι (Λ)).additive_of_preserves_binary_products
          infer_instance
        let Sh := ModSheaf (X I) (Λ)
        let H := (Functor.whiskeringRight Sh Sh Sh).obj a
        have zero (i : ℕ) : (cp ((tower I) ⋙ L) (π I) J i) = 0 :=
          compactFrobeniusRoots_zero ι ψ (Ω:=Alg F) (π I) J p q card (tower I) _ (H.map_isZero (isZero_zero _)) (i:ℤ)
        simp_rw [zero]
        exact alternatingRootPowers_zero n m
      | true =>
        rcases subsingleton_or_nontrivial (chartRing N) with nil|non
        · have eq (i : ℕ) : (cp ((tower I) ⋙ L) (π I) J i) = (cp (tower I) (π I) J i) :=
            roots_fullOpen ι ψ (Ω:=Alg F) (π I) J p q card O (tower I) (fullOfEmpty nil) (i:ℤ)
          simp_rw [eq]
          simpa only [ite_true,empty (I⊔G) nil,sub_zero] using affine I (π I) rfl J
        · have : IsNoetherianRing (chartRing N) := Algebra.FiniteType.isNoetherianRing F (chartRing N)
          have : IsNoetherian (X N) := isNoetherian_Spec.mpr inferInstance
          have twoF : IsUnit (2:Alg F) := by
            have oddF : ringChar F ≠ 2 := (ringChar.eq F p) ▸ hp.symm
            simpa only [map_ofNat] using (Ring.two_ne_zero oddF).isUnit.map (algebraMap F (Alg F))
          let big := ((tower I) ⋙ (up I)) ⋙ etaleModuleOpenPart (Λ) O.ι
          have eq (i : ℕ) : (cp ((tower I) ⋙ L) (π I) J i) = compactFrobeniusRoots ι ψ (Functor.whiskerLeft big (ft (π I) J (i:ℤ))) :=
            roots_smallOpen ι ψ (Ω:=Alg F) (π I) J p q card O (tower I) (i:ℤ)
          simp_rw [eq]
          have diff := affineSignedOpenPowers ι ψ ((cls I) P) ((cls I) Q) (polynomialUnitClass I Q) twoI odd p q card hp h ksc J O fz complement twoF n m
            ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le (principalPolynomial_dimension_le I Q))
          have eqT := signedTower_classes (k:=k) (boundaryQuotientMap_class I N le_sup_left Q P)
            (boundaryQuotientMap_class I N le_sup_left Q Q)
            (cover_finiteEtale (h ((cls I) Q)) ((polynomialUnitClass I Q).map h) (by simpa only [map_ofNat] using twoI.map h)).1
            (cover_finiteEtale ((cls N) Q) (polynomialUnitClass N Q) (by simpa only [map_ofNat] using twoI.map h)).1
          rw [eqT] at diff
          exact diff.trans (congrArg₂ (· - ·) (affine I (π I) rfl J) (affine N (z ≫ (π I)) fz (J.restrictClosed z)))
    · rcases subsingleton_or_nontrivial (chartRing N) with nil|non
      · have zero (i : ℕ) : (cp ((tower I) ⋙ B) (π I) J i) = 0 :=
          compactFrobeniusRoots_zero ι ψ (Ω:=Alg F) (π I) J p q card (tower I) _ (cutBoundary_empty (k:=k) _ O (fullOfEmpty nil)) (i:ℤ)
        simp_rw [zero]
        rw [alternatingRootPowers_zero,supportRowTrace_empty Q v empty N nil]
      · have : IsNoetherianRing (chartRing N) := Algebra.FiniteType.isNoetherianRing F (chartRing N)
        have : IsNoetherian (X N) := isNoetherian_Spec.mpr inferInstance
        let c := signedTower_baseChange (k:=k) h ksc ((cls I) P) ((cls I) Q) ((cls N) P) ((cls N) Q)
          (boundaryQuotientMap_class I N le_sup_left Q P) (boundaryQuotientMap_class I N le_sup_left Q Q)
          (cover_finiteEtale ((cls I) Q) (polynomialUnitClass I Q) twoI).1
          (cover_finiteEtale ((cls N) Q) (polynomialUnitClass N Q) (by simpa only [map_ofNat] using twoI.map h)).1
        have tree : W.pull z = (polynomialSupportTree tail).pull (chart N) := by unfold W; rw [OpenClosedCut.pull_comp,polynomialSupportRow_fac I G Q]
        have eq (i : ℕ) : (cp ((tower I) ⋙ B) (π I) J i) = (cp ((tower N) ⋙ (selector N tail)) (z ≫ (π I)) (J.restrictClosed z) i) := by
          have tr := roots_closedSubtree ι ψ (Ω:=Alg F) (π I) J p q card O z complement (tower I) (tower N) c W (i:ℤ)
          rwa [tree] at tr
        simp_rw [eq]
        exact ih N (z ≫ (π I)) fz (J.restrictClosed z)

end DimensionGrowth.Deligne
