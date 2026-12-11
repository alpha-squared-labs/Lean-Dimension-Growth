/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedFamilyGraphFibres
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericallyEtaleCut
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeSignedFibres
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteCompactification
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonUniversalCompleteIntersection
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocusBaseChange
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The integral parameter space for closed equations with an additive
phase and a quadratic weight. Specialization works on the quotient rings
themselves, including nonreduced and empty fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Fourier.ClosedIncidence
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The equation rows, the phase row and the quadratic-weight row. -/
abbrev Row (m : ℕ) := Fin m ⊕ Bool
abbrev Parameters (n m d : ℕ) := MvPolynomial (Row m × AffineTerms n d) ℤ

variable {n m d : ℕ} {R : Type} [CommRing R]

def universalRows (n m d : ℕ) (i : Row m) : Poly (Parameters n m d) n :=
  affineFromCoefficients (fun e : AffineTerms n d ↦ X (i,e))

def specialize (d : ℕ) (F : Row m → Poly R n) : Parameters n m d →+* R :=
  eval₂Hom (Int.castRingHom R) (fun c ↦ (F c.1).coeff c.2.val)

theorem specialize_row (F : Row m → Poly R n) (cap : ∀ i, (F i).totalDegree ≤ d) (i : Row m) :
    map (specialize d F) (universalRows n m d i) = F i := by
  rw [universalRows,map_affineFromCoefficients]
  simpa [specialize,Function.comp_def] using affineFromCoefficients_recover (F i) (cap i)

def equations (F : Row m → Poly R n) := Ideal.span (Set.range (fun i : Fin m ↦ F (.inl i)))
abbrev Ring (F : Row m → Poly R n) := Poly R n ⧸ equations F
abbrev value (F : Row m → Poly R n) : Ring F := Ideal.Quotient.mk _ (F (.inr false))
abbrev weight (F : Row m → Poly R n) : Ring F := Ideal.Quotient.mk _ (F (.inr true))

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "univRows" => universalRows n m d
local notation "params" => Parameters n m d

def projection (F : Row m → Poly R n) : Spec (.of (Ring F)) ⟶ Spec (.of R) :=
  sp (Ideal.Quotient.mk (equations F)) ≫ Spec.algebraMap R (Poly R n)

section BaseChange
variable {S : Type} [CommRing S] (φ : R →+* S) (F : Row m → Poly R n) (G : Row m → Poly S n)
    (h : ∀ i, map φ (F i) = G i)

include h

theorem equations_map : (equations F).map (map φ) = equations G := by
  unfold equations
  rw [Ideal.map_span,← Set.range_comp]
  congr 2
  funext i
  exact h (.inl i)

def ringMap : Ring F →+* Ring G :=
  closedSectionRingMap (map φ) (equations F) (equations G) (equations_map φ F G h).symm

theorem ringMap_row (i : Row m) :
    ringMap φ F G h (Ideal.Quotient.mk _ (F i)) = Ideal.Quotient.mk _ (G i) :=
  congrArg (Ideal.Quotient.mk _) (h i)

/-- The equations give the cartesian square without taking radicals. -/
theorem cartesian :
    IsPullback (sp (ringMap φ F G h)) (projection G) (projection F) (sp φ) := by
  have ambient := (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map φ (Fin n))).flip
  exact (closedSectionRingMap_cartesian (map φ) (equations F) (equations G)
    (equations_map φ F G h).symm).paste_vert ambient

/-- The quadratic cover of the actual specialized equation ring is the
base change of the same weight cover of the coefficient family. -/
def coverEquiv :=
  @KummerSign.coverBaseChange (Ring F) (Ring G) _ _ (ringMap φ F G h).toAlgebra
    (weight F) (weight G) (ringMap_row φ F G h (.inr true))
end BaseChange

/-- A closed family with two bounded functions, over any coefficient ring,
is a cartesian specialization of this one integral scheme. -/
theorem universalCartesian (F : Row m → Poly R n) (cap : ∀ i, (F i).totalDegree ≤ d) :
    IsPullback (sp (ringMap (specialize d F) (univRows) F (specialize_row F cap)))
      (projection F) (projection (univRows)) (sp (specialize d F)) :=
  cartesian _ _ _ _

def scalePhase (c : R) (F : Row m → Poly R n) : Row m → Poly R n
  | .inl i => F (.inl i)
  | .inr false => C c * F (.inr false)
  | .inr true => F (.inr true)

theorem scalePhase_degree (c : R) (F : Row m → Poly R n) (cap : ∀ i, (F i).totalDegree ≤ d) :
    ∀ i, (scalePhase c F i).totalDegree ≤ d
  | .inl i => cap (.inl i)
  | .inr false => (totalDegree_mul ..).trans (by simpa using cap (.inr false))
  | .inr true => cap (.inr true)

/-- The trace multiplier changes the phase row of the coefficient point.
The source ring of the specialized family is definitionally the old quotient. -/
def scaledSpecialization (c : R) (F : Row m → Poly R n) (cap : ∀ i, (F i).totalDegree ≤ d) :
    Ring (univRows) →+* Ring F :=
  ringMap (specialize d (scalePhase c F)) (univRows) (scalePhase c F)
    (specialize_row _ (scalePhase_degree c F cap))

theorem scaledSpecialization_functions (c : R) (F : Row m → Poly R n) (cap : ∀ i, (F i).totalDegree ≤ d) :
    let α := scaledSpecialization c F cap
    α (value (univRows)) = algebraMap R (Ring F) c * value F ∧ α (weight (univRows)) = weight F := by
  let h := specialize_row (scalePhase c F) (scalePhase_degree c F cap)
  refine ⟨(ringMap_row _ _ _ h (.inr false)).trans ?_, ringMap_row _ _ _ h (.inr true)⟩
  exact map_mul (Ideal.Quotient.mk (equations F)) _ _

section Prime
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [Algebra (ZMod p) k]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "θₚ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
local notation "Λ" t:arg => characterOrderLevel ι (θₚ) ((t:ℕ)+1)
local notation "θ" t:arg => originalOrderCharacter ι (θₚ) t
local notation "shift" t:arg => binaryOrderLevelCongr (characterOrder_eq_primeOrder (p:=p) ι ψ nt) t
local notation "χ" t:arg => ((shift t).toMonoidHom.compAddChar (originalOrderCharacter ι ψ t))

/-- A single multiplier, chosen before the equations, source ring, point,
degree and precision, realizes the original signed compact fibre with the
standard prime-field character at an integral coefficient specialization. -/
theorem primeFieldCompactFibre (odd : p ≠ 2) :
    ∃ a : kˣ, ∀ (R : Type) [CommRing R] [Algebra k R] (n m d : ℕ) (F : Row m → Poly R n)
      (cap : ∀ i, (F i).totalDegree ≤ d) (A : Type) [CommRing A] [Nontrivial A] [Algebra k A]
      [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A] (g : Ring F →+* A)
      (_constants : ∀ c : k, g (algebraMap R (Ring F) (algebraMap k R c)) = algebraMap k A c)
      (et : Algebra.Etale A (KummerSign.Cover (g (weight F)))) (t : ℕ) (S : Type) [CommRing S]
      (f : S →+* Λ t) (Y : Scheme.{0}) (π : Spec (.of A) ⟶ Y)
      [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
      (j : CompactificationOf (Over.mk π)) (z : GeometricPoint Y) (i : ℤ),
      let α := g.comp (scaledSpecialization (algebraMap k R (a:k)) F cap)
      Nonempty (geometricCompactFibre π j (finiteEtaleSignedCoefficient f (g (weight F)) et (g (value F)) (χ t)) z i ≅
        geometricCompactFibre π j (finiteEtaleSignedCoefficient f (g (weight F)) et (α (value (universalRows n m d))) (θ t)) z i) := by
  obtain ⟨a,cmp⟩ := signedCompactFibre_primeFieldParameter (p:=p) ι ψ nt odd
  refine ⟨a,fun R _ _ n m d F cap A _ _ _ _ _ g constants et t S _ f Y π _ _ _ j z i ↦ ?_⟩
  dsimp only
  rw [RingHom.comp_apply,(scaledSpecialization_functions (algebraMap k R (a:k)) F cap).1,map_mul,constants]
  exact cmp A (g (weight F)) et (g (value F)) t S f Y π j z i
end Prime

private theorem projection_eq (F : Row m → Poly R n) :
    projection F = Spec.algebraMap R (Ring F) := by
  unfold projection Spec.algebraMap
  rw [← Spec.map_comp]
  rfl

private instance [IsNoetherianRing R] (F : Row m → Poly R n) :
    LocallyOfFinitePresentation (projection F) := by
  rw [projection_eq]
  exact HasRingHomProperty.Spec_iff.mpr
    (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

private instance (F : Row m → Poly R n) : QuasiCompact (projection F) := by
  rw [projection_eq]
  infer_instance

abbrev componentRing {K : Type} [Field K] {p : ℕ} (Q : PrimeSpectrum (Poly K p)) (D : Poly K p) :=
  Localization.Away (Ideal.Quotient.mk Q.asIdeal D)

abbrev componentMap {K : Type} [Field K] {p : ℕ} (Q : PrimeSpectrum (Poly K p)) (D : Poly K p) :=
  (algebraMap (Poly K p ⧸ Q.asIdeal) (componentRing Q D)).comp (Ideal.Quotient.mk Q.asIdeal)

open Stacks.EtaleCohomology Stacks.ConstantSheaf
attribute [local instance] HasDerivedCategory.standard

/-- The compact image of every signed coefficient has a finite-type
locally constant degree-zero sheaf and vanishes in all other degrees. -/
def SignedCompactImages {A : Type} [CommRing A] {Y : Scheme.{0}} (π : Spec (.of A) ⟶ Y)
    (fin : IsFinite π) (r u : A) : Prop :=
  letI := fin
  ∀ [Nontrivial A] (k : Type) [Field k] [Fintype k] [Algebra k A] (S Λ : Type) [CommRing S] [CommRing Λ]
    (q : S →+* Λ) (χ : AddChar k Λ) (unit : IsUnit u) (two : IsUnit (2 : A)),
    let et := (KummerSign.cover_finiteEtale u unit two).1
    let H := finiteSignedCompact q u et r χ π
    IsFiniteTypeLocallyConstant Λ Y.smallEtaleTopology ((DerivedCategory.Plus.homologyFunctor _ 0).obj H) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj H)

variable (n m d) in
/-- One discriminant-degree bound works in every residue characteristic
for each component whose whole generic fibre lies in the étale locus of
the integral family. On that principal open the actual equation family is
finite étale and the genuine signed compact direct images are lisse. -/
theorem boundedEtaleCut (b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (F : Row m → Poly (Poly K p) n),
      (∀ i, (F i).totalDegree ≤ d) →
      (∀ (i : Row m) (e : AffineTerms n d), ((F i).coeff e.val).totalDegree ≤ b) →
      ∀ Q : PrimeSpectrum (Poly K p),
      (∀ x, projection (univRows) x = PrimeSpectrum.comap
        ((Ideal.Quotient.mk Q.asIdeal).comp (specialize d F)) ⟨⊥,Ideal.isPrime_bot⟩ →
        EtaleAt (projection (univRows)) x) →
      ∃ D : Poly K p, D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧
        let G := fun i ↦ map (componentMap Q D) (F i)
        ∃ fin : IsFinite (projection G), Etale (projection G) ∧
          SignedCompactImages (projection G) fin (value G) (weight G) := by
  classical
  let f := projection (univRows)
  let U : (Spec (.of (Ring (univRows)))).Opens := ⟨{x | EtaleAt f x},isOpen_setOf_etaleAt f⟩
  have : Etale (U.ι ≫ f) := by
    apply (etale_iff_forall_etaleAt _).mpr
    intro x
    obtain ⟨W,hx,hW⟩ := (etaleAt_iff_exists_open f x.val).mp x.property
    let V := U.ι ⁻¹ᵁ W
    refine (etaleAt_iff_exists_open _ x).mpr ⟨V,hx,?_⟩
    rw [show V.ι ≫ U.ι ≫ f = U.ι.resLE W V le_rfl ≫ (W.ι ≫ f) by simp]
    infer_instance
  obtain ⟨tests,cut⟩ := genericallyEtale_genericTests (projection (univRows)) U
  refine ⟨tests.sup (fun t ↦ t.totalDegree*b),fun K _ p F deg coeff Q generic ↦ ?_⟩
  let φ := specialize d F
  let θ := (Ideal.Quotient.mk Q.asIdeal).comp φ
  obtain ⟨r,mem,nz,on⟩ := cut _ θ generic
  let D := φ r
  have nd : D ∉ Q.asIdeal := fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have bound : D.totalDegree ≤ r.totalDegree*b := by
    change (eval₂ (Int.castRingHom (Poly K p)) _ r).totalDegree ≤ _
    rw [show Int.castRingHom (Poly K p) = C.comp (Int.castRingHom K) from Subsingleton.elim ..]
    exact totalDegree_eval₂_C_comp_le r (Int.castRingHom K) (fun i _ ↦ coeff i.1 i.2)
  refine ⟨D,nd,bound.trans (Finset.le_sup (f:=fun t : params ↦ t.totalDegree*b) mem),?_⟩
  let T := componentRing Q D
  let β := componentMap Q D
  let G := fun i ↦ map β (F i)
  let ρ := β.comp φ
  have rows (i) : map ρ ((univRows) i) = G i := by
    rw [show map ρ ((univRows) i) = map β (map φ ((univRows) i)) from (map_map ..).symm,
      specialize_row F deg]
  have base : Spec.algebraMap (Poly K p ⧸ Q.asIdeal) T ≫ sp θ = sp ρ := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  let : IsDomain T := Localization.Away.isDomain
    (fun h ↦ nd (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨fin,et⟩ := on (Spec.algebraMap (Poly K p ⧸ Q.asIdeal) T) (projection G)
    (sp (ringMap ρ (univRows) G rows)) (fun x ↦
      x.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit (S:=T) _))
    (base.symm ▸ (cartesian ρ (univRows) G rows).flip)
  refine ⟨fin,et,?_⟩
  intro _ k _ _ _ S Λ _ _ q χ unit two
  exact finiteEtaleSignedCompact_lisse q (weight G) (KummerSign.cover_finiteEtale _ unit two).1
    (value G) χ (projection G) unit two

end DimensionGrowth.Fourier.ClosedIncidence
