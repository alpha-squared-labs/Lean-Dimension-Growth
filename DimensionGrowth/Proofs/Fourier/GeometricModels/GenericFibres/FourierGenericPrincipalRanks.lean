/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricSectionRankTests
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierNonreducedFibreBudgets
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothPair
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterFibres
import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzConstructibleLineStrata
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks

/-! Rational ranks of the original signed compact diagram on principal opens
of components of a fixed incidence. The budget precedes the polynomial
parameter substitution, the component, the character and the degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients CurveMarkedIdeal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Principal
variable {k A R₀ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R₀] [IsNoetherianRing R₀] (ι : Coeff →+* ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
    (B : BigEtaleSite.{0}) (mem : B.Contains (Spec (.of R₀))) (π : Spec (.of A) ⟶ Spec (.of R₀))
    [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π] (J : CompactificationOf (Over.mk π))
local notation "Y₀" => B.obj (Spec (.of R₀)) mem

omit [IsNoetherianRing R₀] in
private theorem pointOfRange {L : Type} [Field L] [IsAlgClosed L] (φ : R₀ →+* L)
    (Z : B.Scheme) (v : Z.obj ⟶ Spec (.of R₀)) [IsImmersion v]
    (h : (⟨RingHom.ker φ,RingHom.ker_isPrime φ⟩ : PrimeSpectrum R₀) ∈ Set.range v.base) :
    ∃ x : GeometricPoint Z.obj, x.map v = ⟨L,Spec.map (CommRingCat.ofHom φ)⟩ := by
  let b := Spec.map (CommRingCat.ofHom φ)
  obtain ⟨a,fac⟩ := Katz.factorImmersionOfReduced v b (by
    rintro _ ⟨y,rfl⟩
    have eq : b y = (⟨RingHom.ker φ,RingHom.ker_isPrime φ⟩ : PrimeSpectrum R₀) := by
      apply PrimeSpectrum.ext
      ext c
      change φ c ∈ y.asIdeal ↔ φ c = 0
      rw [y.asIdeal.eq_bot_of_prime,Ideal.mem_bot]
    rwa [eq])
  exact ⟨⟨L,a⟩,congrArg (fun f ↦ (⟨L,f⟩ : GeometricPoint (Spec (.of R₀)))) fac⟩

include mem in
/-- For a fixed affine incidence, each irreducible parameter component admits
a degree-bounded principal cut where all characteristic-zero fibre ranks agree.
The character, cohomological degree, coefficient substitution, and prime ideal
are chosen after the bound. -/
theorem geometricSignedRanks_boundedPrincipalComponent (hA : B.Contains (Spec (.of A))) (unit : IsUnit u)
    (odd : ringChar k ≠ 2) {K : Type} [Field K] [PerfectField K] (base : Spec (.of R₀) ⟶ Spec (.of K))
    [LocallyOfFiniteType base] (w : R₀ → ℕ) : ∃ N : ℕ, ∀ (L : Type) [Field L] [IsAlgClosed L] (p : ℕ)
      (φ : R₀ →+* Poly L p), (∀ b,(φ b).totalDegree ≤ w b) → ∀ P : PrimeSpectrum (Poly L p),
      ∃ D : Poly L p, D ∉ P.asIdeal ∧ D.totalDegree ≤ N ∧
        ∀ z ∈ zeroLocus L P.asIdeal, eval z D ≠ 0 → ∀ t ∈ zeroLocus L P.asIdeal, eval t D ≠ 0 →
        ∀ (ψ : AddChar k ℂ) (i : ℤ),
          let point (a : Vec L p) : GeometricPoint (Spec (.of R₀)) := ⟨L,Spec.map (CommRingCat.ofHom ((eval a).comp φ))⟩
          geometricSignedFibreRank ι u et r B (Y₀) π J ψ (point z) i = geometricSignedFibreRank ι u et r B (Y₀) π J ψ (point t) i := by
  obtain ⟨s,irr,_,_,loc⟩ := signedOrder_allCharactersStratification ι u et r B (Y₀) π J hA unit odd base
  obtain ⟨N,cut⟩ := stratification_boundedComponent B mem s w
  refine ⟨N,fun L _ _ p φ cap P ↦ ?_⟩
  obtain ⟨a,D,nz,deg,on⟩ := cut L p φ cap P
  let v := B.inclusion.map (s.inclusion a)
  have := s.isImmersion a
  let : IrreducibleSpace (s.piece a).obj := irr a
  let : ConnectedSpace (s.piece a).obj := IrreducibleSpace.connectedSpace (s.piece a).obj
  have liftPoint (x : Vec L p) (hx : x ∈ zeroLocus L P.asIdeal) (nd : eval x D ≠ 0) :=
    pointOfRange B ((eval x).comp φ) (s.piece a) v (on (parameterPoint (aeval x))
      (by intro b hb; change aeval x b=0; exact hx b hb)
      (by change ¬ aeval x D=0; simpa only [aeval_eq_eval] using nd))
  refine ⟨D,nz,deg,fun z hz dz t ht dt ψ i ↦ ?_⟩
  obtain ⟨x,ex⟩ := liftPoint z hz dz
  obtain ⟨y,ey⟩ := liftPoint t ht dt
  have eq := signedStratum_fibreOrderRank_eq ι ψ u et r B (Y₀) π J (s.piece a) v i (fun n ↦ loc ψ a n i) x y
  change geometricSignedFibreRank ι u et r B (Y₀) π J ψ (x.map v) i = geometricSignedFibreRank ι u et r B (Y₀) π J ψ (y.map v) i at eq
  rwa [ex,ey] at eq
end Principal

section SmoothPair
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]

/-- On a smooth proper pair with additive coboundary, rational compact ranks
of the genuine tower are constant on the image of any connected parameter
scheme, in all degrees and for every character and quadratic unit. -/
theorem smoothPair_coboundary_geometricRanks (ι : Coeff →+* ℂ) (r w : A) (unit : IsUnit w)
    (et : Algebra.Etale A (Cover w)) (odd : ringChar k ≠ 2) (B : BigEtaleSite.{0}) (Y : B.Scheme)
    [IsNoetherian Y.obj] (s : Y.obj ⟶ Spec (.of k)) {X V : Scheme.{0}} (f : X ⟶ Y.obj) [Smooth f] [IsProper f]
    (u : Spec (.of A) ⟶ X) [IsOpenImmersion u] [QuasiCompact u] (v : V ⟶ X) [IsClosedImmersion v] [Smooth (v ≫ f)]
    (outside : Set.range u.base = (Set.range v.base)ᶜ) (j : CompactificationOf (Over.mk (u ≫ f)))
    (c : A) (root : c^Fintype.card k-c = r) (Z : B.Scheme) [ConnectedSpace Z.obj] (g : Z.obj ⟶ Y.obj)
    (x y : GeometricPoint Z.obj) (ψ : AddChar k ℂ) (i : ℤ) :
    geometricSignedFibreRank ι w et r B Y (u ≫ f) j ψ (x.map g) i =
      geometricSignedFibreRank ι w et r B Y (u ≫ f) j ψ (y.map g) i := by
  have loc := signedOrder_smoothPair_of_coboundary ι ψ r w unit et odd B Y s f u v outside j c root g
  exact signedStratum_fibreOrderRank_eq ι ψ w et r B Y (u ≫ f) j Z g i (fun n ↦ loc n i) x y
end SmoothPair

section Equations
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] {n p : ℕ}
    (I : Ideal (Poly R n)) [Nontrivial (Poly R n ⧸ I)] (F H : Poly R n)
    (ι : Coeff →+* ℂ) (et : Algebra.Etale (Poly R n ⧸ I) (Cover (Ideal.Quotient.mk I H)))
local notation "Ω" => Alg k
local notation "π" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.algebraMap R (Poly R n)
local notation "w₀" => Ideal.Quotient.mk I H
local notation "r₀" => Ideal.Quotient.mk I F
local notation "fibre" a:arg => zeroLocus (Ω) (I.map (MvPolynomial.map (σ:=Fin n) (AlgHom.toRingHom a)))
local notation "valPoly" a:arg => MvPolynomial.map (AlgHom.toRingHom a) F
local notation "unitPoly" a:arg => MvPolynomial.map (AlgHom.toRingHom a) H

omit [Fintype k] [Nontrivial (Poly R n ⧸ I)] in
private theorem specializedUnit (unit : IsUnit (w₀)) (a : R →ₐ[k] Ω) :
    ∀ x ∈ fibre a, eval x (unitPoly a) ≠ 0 := by
  intro x hx
  let e := (eval x).comp (MvPolynomial.map (σ:=Fin n) a.toRingHom)
  let b := Ideal.Quotient.lift I e (fun G hG ↦ hx _ (Ideal.mem_map_of_mem _ hG))
  exact (unit.map b).ne_zero

/-- On every closed fibre the original shared rank equals the rank of the
actual signed compact tower. Empty and nonreduced fibres are included. Only
the restrictions of the defining functions to the set of points are used. -/
theorem closedFamily_geometricRank (E : EtaleData) (P : Phase k p n) (z : Vec (Ω) p)
    (a : R →ₐ[k] Ω) (dom : P.domain z = fibre a)
    (val : represents (valPoly a) (P.domain z) (P.value z)) (wt : represents (unitPoly a) (P.domain z) (P.unit z))
    (unit : IsUnit (w₀)) (odd : ringChar k ≠ 2) (B : BigEtaleSite.{0}) (mem : B.Contains (Spec (.of R)))
    [IsSeparated (π)] [LocallyOfFinitePresentation (π)] [QuasiCompact (π)]
    (J : CompactificationOf (Over.mk (π))) (ψ : AddChar k ℂ) (i : ℕ) :
    (E.withGeometricRanks ι).rank P ψ z i =
      geometricSignedFibreRank ι (w₀) et (r₀) B (B.obj _ mem) (π) J ψ ⟨Ω,Spec.map (CommRingCat.ofHom a.toRingHom)⟩ i := by
  let S := fibre a
  let f := valPoly a
  let h := unitPoly a
  let T := geometricPolynomialPhaseWithUnit S f (fun x ↦ eval x h)
  let Jp := CompactificationOf.ofProper (𝟙 (Spec (.of (Ω))))
  refine Eq.trans ?_ (signedDirectImagePointRank_eq_geometricFibre ι (w₀) et (r₀) B (B.obj _ mem) (π) J ψ
    ⟨Ω,Spec.map (CommRingCat.ofHom a.toRingHom)⟩ Jp i)
  by_cases pt : S.Nonempty
  · obtain ⟨c,cx⟩ := zeroLocus_complexity (I.map (MvPolynomial.map a.toRingHom))
    have nz := specializedUnit I H unit a
    let M := polynomialConstructibleModel (k:=k) S f ⟨c,cx⟩ pt
    let U := polynomialConstructibleModel (k:=k) S h ⟨c,cx⟩ pt
    have h₁ := ranks_of_representatives E ι P z f h val wt (dom ▸ ⟨c,cx⟩) (dom ▸ nz) odd ψ i
    have h₂ := geometricRanks_weightedPolynomial S f h ⟨c,cx⟩ nz odd ι ψ i E
    have transport {V W : Set (Vec (Ω) n)} (eq : V=W) (cV : ∃ d,complexity V d) (cW : ∃ d,complexity W d)
        (nV : ∀ x ∈ V,eval x h ≠ 0) (nW : ∀ x ∈ W,eval x h ≠ 0) :
        Module.finrank Coeff (geometricWeightedPolynomialCompactModule V f h cV nV odd ι ψ i) =
        Module.finrank Coeff (geometricWeightedPolynomialCompactModule W f h cW nW odd ι ψ i) := by subst W; rfl
    exact (h₁.trans (transport dom _ _ _ _)).trans (h₂.symm.trans ((geometricRanks_signedModel E ι T ψ 0 M U cx odd nz i).trans
      (nonreducedClosedFamily_signedRank a I F H ι ψ et J Jp odd pt nz i).symm))
  · have empty := Set.not_nonempty_iff_eq_empty.mp pt
    have he := dom.trans empty
    have low : affineDim (P.domain z) ≤ 1 := by
      rw [he,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    exact ((geometricRanks_low E ι P ψ z i low).trans (geometricOpenRanks_empty E ι P ψ z i he)).trans
      (emptyClosedFamily_signedRank a I F H ι ψ et J Jp empty i).symm

local notation "atPoint" φ:arg z:arg => ((MvPolynomial.aeval (R:=Ω) z).restrictScalars k).comp φ

/-- The common geometric realization has constant rank in every degree on
one bounded principal open of each irreducible input component of a fixed
closed equation family, simultaneously for every additive character.
No reducedness of the specialized ideals is needed. -/
theorem closedFamily_boundedPrincipalRanks [IsNoetherianRing R] (unit : IsUnit (w₀)) (odd : ringChar k ≠ 2)
    (B : BigEtaleSite.{0}) (mem : B.Contains (Spec (.of R))) (src : B.Contains (Spec (.of (Poly R n ⧸ I))))
    [IsSeparated (π)] [LocallyOfFinitePresentation (π)] [QuasiCompact (π)] (J : CompactificationOf (Over.mk (π)))
    {K : Type} [Field K] [PerfectField K] (base : Spec (.of R) ⟶ Spec (.of K)) [LocallyOfFiniteType base]
    (w : R → ℕ) : ∃ N : ℕ, ∀ (p : ℕ) (φ : R →ₐ[k] Poly (Ω) p), (∀ b,(φ b).totalDegree ≤ w b) →
      ∀ Q : PrimeSpectrum (Poly (Ω) p), ∃ D : Poly (Ω) p, D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧
      ∀ (E : EtaleData) (P : Phase k p n),
        (∀ z ∈ zeroLocus (Ω) Q.asIdeal, eval z D ≠ 0 →
          P.domain z = fibre (atPoint φ z) ∧ represents (valPoly (atPoint φ z)) (P.domain z) (P.value z) ∧
            represents (unitPoly (atPoint φ z)) (P.domain z) (P.unit z)) →
        ∀ z ∈ zeroLocus (Ω) Q.asIdeal, eval z D ≠ 0 → ∀ t ∈ zeroLocus (Ω) Q.asIdeal, eval t D ≠ 0 →
        ∀ (ψ : AddChar k ℂ) (i : ℕ), (E.withGeometricRanks ι).rank P ψ z i = (E.withGeometricRanks ι).rank P ψ t i := by
  have two : IsUnit (2 : Poly R n ⧸ I) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k _)
  let et := (cover_finiteEtale (w₀) unit two).1
  obtain ⟨N,cut⟩ := geometricSignedRanks_boundedPrincipalComponent ι (w₀) et (r₀) B mem (π) J src unit odd base w
  refine ⟨N,fun p φ cap Q ↦ ?_⟩
  obtain ⟨D,nz,deg,constant⟩ := cut (Ω) p φ.toRingHom cap Q
  refine ⟨D,nz,deg,fun E P model z hz dz t ht dt ψ i ↦ ?_⟩
  have compare (x : Vec (Ω) p) (hx : x ∈ zeroLocus (Ω) Q.asIdeal) (nd : eval x D ≠ 0) := by
    obtain ⟨dom,val,wt⟩ := model x hx nd
    exact closedFamily_geometricRank I F H ι et E P x (atPoint φ x) dom val wt unit odd B mem J ψ i
  exact (compare z hz dz).trans ((constant z hz dz t ht dt ψ i).trans (compare t ht dt).symm)

/-- For each top component, a coordinate stratum of bounded complexity
satisfies the dense-piece conclusion of generic rank support for all degrees
and characters at once. The source equations and arithmetic chart are fixed
before the bound; the component and polynomial substitution are arbitrary. -/
theorem closedFamily_genericRankSupportPiece [IsNoetherianRing R] (unit : IsUnit (w₀)) (odd : ringChar k ≠ 2)
    (B : BigEtaleSite.{0}) (mem : B.Contains (Spec (.of R))) (src : B.Contains (Spec (.of (Poly R n ⧸ I))))
    [IsSeparated (π)] [LocallyOfFinitePresentation (π)] [QuasiCompact (π)] (J : CompactificationOf (Over.mk (π)))
    {K : Type} [Field K] [PerfectField K] (base : Spec (.of R) ⟶ Spec (.of K)) [LocallyOfFiniteType base]
    (p : ℕ) (w : R → ℕ) : ∃ N : ℕ, ∀ (φ : R →ₐ[k] Poly (Ω) p), (∀ b,(φ b).totalDegree ≤ w b) →
      ∀ (e : ℕ) (S C : Set (Vec (Ω) p)), topComponent S C e → ∃ U, complexity U N ∧
        dimAtMost (C \ U) ((e:ℤ)-1) ∧
        ∀ (E : EtaleData) (P : Phase k p n),
          (∀ z ∈ U, P.domain z = fibre (atPoint φ z) ∧ represents (valPoly (atPoint φ z)) (P.domain z) (P.value z) ∧
            represents (unitPoly (atPoint φ z)) (P.domain z) (P.unit z)) →
          ∀ z ∈ U, ∀ t ∈ U, ∀ (ψ : AddChar k ℂ) (i : ℕ), (E.withGeometricRanks ι).rank P ψ z i = (E.withGeometricRanks ι).rank P ψ t i := by
  have two : IsUnit (2 : Poly R n ⧸ I) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k _)
  let et := (cover_finiteEtale (w₀) unit two).1
  let Y := B.obj (Spec (.of R)) mem
  obtain ⟨N,s,_,irr,parts,loc⟩ := signedOrder_boundedParameterStrata ι (w₀) et (r₀) B mem (π) J src unit odd base p w
  obtain ⟨_,cut⟩ := stratification_boundedComponent B mem s w
  refine ⟨N,fun φ cap e S C top ↦ ?_⟩
  let Q : PrimeSpectrum (Poly (Ω) p) := ⟨vanishingIdeal (Ω) C,top.2.1⟩
  let : (vanishingIdeal (Ω) C).IsPrime := top.2.1
  obtain ⟨a,D,nz,_,hit⟩ := cut (Ω) p φ.toRingHom cap Q
  let v := B.inclusion.map (s.inclusion a)
  let U : Set (Vec (Ω) p) := {z | PrimeSpectrum.comap φ.toRingHom (parameterPoint (aeval z)) ∈ Set.range v.base}
  have drop : dimAtMost (C \ U) ((e:ℤ)-1) := by
    apply principalCut_dimension C top.2.2.1 nz Set.sdiff_subset
    intro z hz
    by_contra nd
    apply hz.2
    exact hit (parameterPoint (aeval z)) (fun q hq ↦ hq z hz.1) (by change ¬aeval z D=0; simpa only [aeval_eq_eval] using nd)
  refine ⟨U,(parts (Ω) φ.toRingHom cap).1 a,drop,fun E P model z hz t ht ψ i ↦ ?_⟩
  let : IrreducibleSpace (s.piece a).obj := irr a
  let : ConnectedSpace (s.piece a).obj := IrreducibleSpace.connectedSpace (s.piece a).obj
  have := s.isImmersion a
  have liftPoint (x : Vec (Ω) p) (hx : x ∈ U) := pointOfRange B ((eval x).comp φ.toRingHom) (s.piece a) v hx
  obtain ⟨x,ex⟩ := liftPoint z hz
  obtain ⟨y,ey⟩ := liftPoint t ht
  have eq := signedStratum_fibreOrderRank_eq ι ψ (w₀) et (r₀) B Y (π) J (s.piece a) v i (fun m ↦ loc ψ a m i) x y
  change geometricSignedFibreRank ι (w₀) et (r₀) B Y (π) J ψ (x.map v) i =
    geometricSignedFibreRank ι (w₀) et (r₀) B Y (π) J ψ (y.map v) i at eq
  rw [ex,ey] at eq
  have compare (b : Vec (Ω) p) (hb : b ∈ U) := closedFamily_geometricRank I F H ι et E P b
    (atPoint φ b) (model b hb).1 (model b hb).2.1 (model b hb).2.2 unit odd B mem J ψ i
  exact (compare z hz).trans (eq.trans (compare t ht).symm)

/-- When this closed equation family is a smooth proper pair with a global
Artin–Schreier coboundary, its original common ranks agree on the entire
connected parameter base. The quadratic polynomial may vary in the fibres. -/
theorem closedFamily_smoothPair_constantRanks [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
    [IsIntegral (Spec (.of (Poly R n ⧸ I)))] [IsNormal (Spec (.of (Poly R n ⧸ I)))]
    (unit : IsUnit (w₀)) (odd : ringChar k ≠ 2) (B : BigEtaleSite.{0}) (mem : B.Contains (Spec (.of R)))
    [IsSeparated (π)] [LocallyOfFinitePresentation (π)] [QuasiCompact (π)] (J : CompactificationOf (Over.mk (π)))
    {X V : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Smooth f] [IsProper f]
    (u : Spec (.of (Poly R n ⧸ I)) ⟶ X) [IsOpenImmersion u] [QuasiCompact u] (proj : u ≫ f = (π))
    (v : V ⟶ X) [IsClosedImmersion v] [Smooth (v ≫ f)] (outside : Set.range u.base = (Set.range v.base)ᶜ)
    (c : Poly R n ⧸ I) (root : c ^ Fintype.card k - c = (r₀))
    (E : EtaleData) (P : Phase k p n) (U : Set (Vec (Ω) p)) (a : Vec (Ω) p → R →ₐ[k] Ω)
    (model : ∀ x ∈ U, P.domain x = fibre (a x) ∧ represents (valPoly (a x)) (P.domain x) (P.value x) ∧
      represents (unitPoly (a x)) (P.domain x) (P.unit x)) (z : Vec (Ω) p) (hz : z ∈ U) (t : Vec (Ω) p) (ht : t ∈ U)
    (ψ : AddChar k ℂ) (i : ℕ) : (E.withGeometricRanks ι).rank P ψ z i = (E.withGeometricRanks ι).rank P ψ t i := by
  have two : IsUnit (2 : Poly R n ⧸ I) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k _)
  let et := (cover_finiteEtale (w₀) unit two).1
  let Y := B.obj (Spec (.of R)) mem
  let point (x : Vec (Ω) p) : GeometricPoint Y.obj := ⟨Ω,Spec.map (CommRingCat.ofHom (a x).toRingHom)⟩
  have transport (q : Spec (.of (Poly R n ⧸ I)) ⟶ Y.obj) (h : q = (π)) : ∃ J' : CompactificationOf (Over.mk q),
      ∀ x, geometricSignedFibreRank ι (w₀) et (r₀) B Y q J' ψ (point x) i =
        geometricSignedFibreRank ι (w₀) et (r₀) B Y (π) J ψ (point x) i := by
    subst q
    exact ⟨J,fun _ ↦ rfl⟩
  obtain ⟨J',cast⟩ := transport (u ≫ f) proj
  have : ConnectedSpace Y.obj := inferInstanceAs (ConnectedSpace (Spec (.of R)))
  have : IsNoetherian Y.obj := inferInstanceAs (IsNoetherian (Spec (.of R)))
  have idPt (x : Vec (Ω) p) : (point x).map (𝟙 Y.obj) = point x :=
    congrArg (fun h ↦ (⟨Ω,h⟩ : GeometricPoint Y.obj)) (Category.comp_id _)
  have same := smoothPair_coboundary_geometricRanks ι (r₀) (w₀) unit et odd B Y (Spec.algebraMap k R) f
    u v outside J' c root Y (𝟙 _) (point z) (point t) ψ i
  rw [idPt,idPt,cast,cast] at same
  have compare (x : Vec (Ω) p) (hx : x ∈ U) := closedFamily_geometricRank I F H ι et E P x
    (a x) (model x hx).1 (model x hx).2.1 (model x hx).2.2 unit odd B mem J ψ i
  exact (compare z hz).trans (same.trans (compare t ht).symm)
end Equations

end DimensionGrowth.Fourier
