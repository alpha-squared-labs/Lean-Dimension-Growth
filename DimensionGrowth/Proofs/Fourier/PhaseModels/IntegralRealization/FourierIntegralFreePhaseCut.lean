/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralClosedIncidence
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierEmptyTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderLocalLine
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCompactAmplitude
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierChartPresentation
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform cuts for phases linear in a block of free affine coordinates.
The coefficient scheme includes the original closed equations, the slopes,
the residual phase and the quadratic weight. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial PrimeSpectrum Topology
namespace DimensionGrowth.Fourier.ClosedIncidence
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

private theorem projection_constructible {n q : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : Row q → Poly R n) : IsConstructible (Set.range (projection F)) := by
  have hp : projection F = Spec.algebraMap R (Ring F) := by
    unfold projection Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  have : LocallyOfFinitePresentation (projection F) := by
    rw [hp]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  have : QuasiCompact (projection F) := by rw [hp]; infer_instance
  simpa only [Set.image_univ] using (projection F).isConstructible_image
    (s := Set.univ) .univ

/-- An empty generic fibre of the integral incidence stays empty over one
principal chart of uniformly bounded degree in every characteristic. -/
theorem boundedEmptyCut (n q d b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (F : Row q → Poly (Poly K p) n)
      (_cap : ∀ i, (F i).totalDegree ≤ d)
      (_coeff : ∀ (i : Row q) (e : AffineTerms n d), ((F i).coeff e.val).totalDegree ≤ b)
      (Q : PrimeSpectrum (Poly K p)),
      comap ((Ideal.Quotient.mk Q.asIdeal).comp (specialize d F)) ⟨⊥,Ideal.isPrime_bot⟩ ∉
        Set.range (projection (universalRows n q d)) →
      ∃ D : Poly K p, D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧
        Subsingleton (Ring (fun i ↦ map (componentMap Q D) (F i))) := by
  classical
  let U := universalRows n q d
  let f := projection U
  have hc := (projection_constructible U).compl
  obtain ⟨t,ht⟩ := exists_constructibleSetData_iff.mpr hc
  refine ⟨t.sup (fun c ↦ c.f.totalDegree*b),fun K _ p F cap coeff Q generic ↦ ?_⟩
  let φ := specialize d F
  let θ := (Ideal.Quotient.mk Q.asIdeal).comp φ
  let η : PrimeSpectrum (Poly K p ⧸ Q.asIdeal) := ⟨⊥,Ideal.isPrime_bot⟩
  change comap θ η ∈ (Set.range f)ᶜ at generic
  rw [← ht] at generic
  obtain ⟨c,mem,atη⟩ := Set.mem_iUnion₂.mp generic
  have nz : θ c.f ≠ 0 := fun h ↦ atη.2 (Set.singleton_subset_iff.mpr h)
  let D := φ c.f
  have nd : D ∉ Q.asIdeal := fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have bound : D.totalDegree ≤ c.f.totalDegree*b := by
    change (eval₂ (Int.castRingHom (Poly K p)) _ c.f).totalDegree ≤ _
    rw [show Int.castRingHom (Poly K p) = C.comp (Int.castRingHom K) from Subsingleton.elim ..]
    exact totalDegree_eval₂_C_comp_le c.f (Int.castRingHom K) (fun i _ ↦ coeff i.1 i.2)
  refine ⟨D,nd,bound.trans (Finset.le_sup (f:=fun c ↦ c.f.totalDegree*b) mem),?_⟩
  have outside (x : PrimeSpectrum (Poly K p ⧸ Q.asIdeal)) (hx : θ c.f ∉ x.asIdeal) :
      comap θ x ∉ Set.range f := by
    change comap θ x ∈ (Set.range f)ᶜ
    rw [← ht]
    refine Set.mem_iUnion₂.mpr ⟨c,mem,fun z hz ↦ ?_,fun h ↦ hx (h (Set.mem_singleton _))⟩
    have ze : θ z = 0 := atη.1 hz
    change θ z ∈ x.asIdeal
    simpa only [ze] using x.asIdeal.zero_mem
  let T := componentRing Q D
  let β := componentMap Q D
  let G := fun i ↦ map β (F i)
  let ρ := β.comp φ
  have rows (i) : map ρ (U i) = G i := by
    rw [show map ρ (U i) = map β (map φ (U i)) from (map_map ..).symm, specialize_row F cap]
  let s := Spec.algebraMap (Poly K p ⧸ Q.asIdeal) T
  have base : s ≫ sp θ = sp ρ := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  apply PrimeSpectrum.isEmpty_iff_subsingleton.mp
  refine ⟨fun y ↦ ?_⟩
  let z := projection G y
  have hx : θ c.f ∉ (s z).asIdeal := z.asIdeal.notMem_of_isUnit
    (IsLocalization.Away.algebraMap_isUnit (S:=T) _)
  apply outside (s z) hx
  refine ⟨(sp (ringMap ρ U G rows)) y,?_⟩
  have sq := (cartesian ρ U G rows).w
  rw [← base] at sq
  exact congrArg (fun h : Spec (.of (Ring G)) ⟶ Spec (.of (Parameters n q d)) ↦ h y) sq

variable {m r n : ℕ} {R : Type} [CommRing R]

/-- Keep the original closed equations, the residual phase and the weight. -/
def residualRows (m r : ℕ) (F : Row (m+r) → Poly R n) : Row m → Poly R n
  | .inl i => F (.inl (Fin.castAdd r i))
  | .inr j => F (.inr j)

/-- The remaining rows give the slopes in the original equation ring. -/
def slope (m r : ℕ) (F : Row (m+r) → Poly R n) (j : Fin r) : Ring (residualRows m r F) :=
  Ideal.Quotient.mk _ (F (.inl (Fin.natAdd m j)))

/-- After passing to the residual family the simultaneous incidence is
cut out by precisely the slope ideal, including the nilpotent structure. -/
theorem equations_map_to_residual (m r : ℕ) (F : Row (m+r) → Poly R n) :
    (equations F).map (Ideal.Quotient.mk (equations (residualRows m r F))) =
      Ideal.span (Set.range (slope m r F)) := by
  let π := Ideal.Quotient.mk (equations (residualRows m r F))
  change (Ideal.span (Set.range (fun i : Fin (m+r) ↦ F (.inl i)))).map π = _
  rw [Ideal.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Fin.addCases (motive := fun i ↦ (π (F (.inl i))) ∈ Ideal.span (Set.range (slope m r F))) ?_ ?_ i
    · intro v
      have hv : π (F (.inl (Fin.castAdd r v))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self v))
      rw [hv]
      exact Ideal.zero_mem _
    · exact fun j ↦ Ideal.subset_span (Set.mem_range_self j)
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Ideal.subset_span ⟨Fin.natAdd m j,rfl⟩

/-- Quotienting by the joint equations kills the remaining spectrum
exactly when the slopes generate the unit ideal on the residual family. -/
theorem unitSlopes_of_empty (F : Row (m+r) → Poly R n) (empty : Subsingleton (Ring F)) :
    Ideal.span (Set.range (slope m r F)) = ⊤ := by
  rw [← equations_map_to_residual,Ideal.Quotient.subsingleton_iff.mp empty,Ideal.map_top]

open BettiPhaseGraph EndpointOrthogonality EllipticArtinSchreier Stacks.ArtinSchreier Stacks.EtaleCohomology
open MonoidalCategory Opposite
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel multiplierRing_nontrivial
local notation "Mod" R:arg X:arg => EtaleModules.{0,0} R X
local notation "base" S:arg => Spec (CommRingCat.of S)
local notation "liftMod" O:arg S:arg => sheafCompose (base S).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} O)

section Tower
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (S : CommAlgCat.{0} L) [Nontrivial S]
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" r:arg => multiplierSpec (multiplierGround S r)

/-- The integral trace tower on the free affine coordinates, tensored by
the pullback of a coefficient from their base. -/
def freePhaseTower (r : ℕ) (a : Fin r → S) (b : S) (N : Mod (O) (base S)) :=
  (orderTraceDiagram ι ψ L (multiplierLinearPhase r a b) ⋙ liftMod (O) ↥(multiplierRing S r)) ⋙
    tensorRight ((etaleModuleInverseImage.{0,0} (O) (π r)).obj N)

/-- If the slopes generate one, the entire compact cohomology diagram
vanishes for every locally free base twist. -/
theorem freePhaseTower_vanishes (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (r : ℕ) (a : Fin r → S) (b : S) (unit : Ideal.span (Set.range a) = ⊤)
    {W : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W]
    (g : (base S) ⟶ W) [IsSeparated g] [LocallyOfFiniteType g]
    (j : CompactificationOf (Over.mk ((π r) ≫ g))) (q : ℤ) (N : Mod (O) (base S))
    (free : IsLocallyFreeEtaleModule (O) N) :
    IsZero (freePhaseTower ι ψ L S r a b N ⋙ multiplierCompactDegree (O) ((π r) ≫ g) j q) := by
  let B := BigEtaleSite.ofSet ({base (Polynomial L)} : Set Scheme.{0})
  obtain ⟨o⟩ := nonempty_finiteEtaleFiber_cover L (Polynomial.X : Polynomial L) (affineLineOrigin L)
  have : LocallyOfFiniteType (affineLineStructureMap L) := locallyOfFiniteType_specPolynomial L
  let j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)) := Nonempty.some IsCofiltered.nonempty
  let i := multiplierSpec (multiplierZeroMap r S a)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  have : QuasiCompact (i ≫ g) := quasiCompact_of_compactSpace _
  let jz : CompactificationOf (Over.mk (i ≫ g)) := Nonempty.some IsCofiltered.nonempty
  have : Subsingleton ↥(multiplierZeroRing r S a) := (multiplierZeroRing_subsingleton_iff L S r a).mpr unit
  exact projectMultiplierAbsoluteTower_empty ι ψ L B o j₀ odd nt S r a b g j jz q N free

/-- Over a geometric field the same zero comparison gives rank zero
after the original inverse limit and extension to the character field. -/
theorem freePhaseTower_rank_zero (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (r : ℕ) (a : Fin r → S) (b : S) (unit : Ideal.span (Set.range a) = ⊤)
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (g : (base S) ⟶ base Ω) [IsSeparated g] [LocallyOfFiniteType g]
    (j : CompactificationOf (Over.mk ((π r) ≫ g))) (q : ℤ) (N : Mod (O) (base S))
    (free : IsLocallyFreeEtaleModule (O) N) :
    multiplierCompactOrderRank ι ψ ((π r) ≫ g) j q (freePhaseTower ι ψ L S r a b N) = 0 := by
  have zero := freePhaseTower_vanishes ι ψ L S odd nt r a b unit g j q N free
  let Γ := etaleModuleGlobalSections.{0,0} (O) (base Ω)
  apply multiplierCompactOrderRank_zero_of_levels
  intro v
  exact (Γ.map_isZero ((Functor.isZero_iff _).mp zero v)).of_iso
    ((geometricCompactDegreeModuleIso (O) Ω ((π r) ≫ g) j q).app ((freePhaseTower ι ψ L S r a b N).obj v))

end Tower

theorem freePhaseTwoUnit {k L : Type} [Field k] [Field L] [Algebra k L]
    (S : CommAlgCat.{0} L) (odd : ringChar k ≠ 2) : IsUnit (2 : S) := by
  simpa only [map_ofNat] using ((Ring.two_ne_zero odd).isUnit.map (algebraMap k L)).map (algebraMap L S)

/-- All finite fields of odd characteristic, their finite extensions,
their nontrivial characters and every specialization of the residual
equation algebra use the same chart. The coefficient is the original
quadratic sign line attached to the weight. -/
def FreePhaseSignedImages {A : Type} [CommRing A] (r : ℕ) (a : Fin r → A) (b u : A) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (_nt : ψ ≠ 1) (L : Type) [Field L] [Fintype L] [Algebra k L]
    (S : CommAlgCat.{0} L) [Nontrivial S] (σ : A →+* S) (hu : IsUnit (σ u))
    (W : Scheme.{0}) [CompactSpace W] [QuasiSeparatedSpace W] (g : (base S) ⟶ W)
    [IsSeparated g] [LocallyOfFiniteType g]
    (j : CompactificationOf (Over.mk (multiplierSpec (multiplierGround S r) ≫ g))) (q : ℤ),
    let O := ↥(characterOrder ι ψ)
    let et := (KummerSign.cover_finiteEtale (σ u) hu (freePhaseTwoUnit S odd)).1
    let N := (liftMod O S).obj (KummerSign.signSheaf (σ u) et O)
    IsZero (freePhaseTower ι ψ L S r (σ ∘ a) (σ b) N ⋙
      multiplierCompactDegree O (multiplierSpec (multiplierGround S r) ≫ g) j q)

theorem signedImages_of_unitSlopes {A : Type} [CommRing A] (r : ℕ) (a : Fin r → A) (b u : A)
    (unit : Ideal.span (Set.range a) = ⊤) : FreePhaseSignedImages r a b u := by
  intro k _ _ ι ψ odd nt L _ _ _ S _ σ hu W _ _ g _ _ j q
  have span : Ideal.span (Set.range (σ ∘ a)) = ⊤ := by
    rw [Set.range_comp,← Ideal.map_span,unit,Ideal.map_top]
  have two := freePhaseTwoUnit S odd
  exact freePhaseTower_vanishes ι ψ L S odd nt r (σ ∘ a) (σ b) span g j q _
    (liftedLine_locallyFree _ _ (KummerSign.signSheaf_isLocallyLine (σ u) _ hu two))

/-- Uniform positive-dimensional vanishing on the component cut.
The hypothesis tests the common zero incidence in the generic fibre,
without requiring any specified slope to be a unit. -/
theorem boundedFreePhaseCut (n m r d b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (F : Row (m+r) → Poly (Poly K p) n)
      (_cap : ∀ i, (F i).totalDegree ≤ d)
      (_coeff : ∀ (i : Row (m+r)) (e : AffineTerms n d), ((F i).coeff e.val).totalDegree ≤ b)
      (Q : PrimeSpectrum (Poly K p)),
      comap ((Ideal.Quotient.mk Q.asIdeal).comp (specialize d F)) ⟨⊥,Ideal.isPrime_bot⟩ ∉
        Set.range (projection (universalRows n (m+r) d)) →
      ∃ D : Poly K p, D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧
        let G := fun i ↦ map (componentMap Q D) (F i)
        let H := residualRows m r G
        Ideal.span (Set.range (slope m r G)) = ⊤ ∧
          FreePhaseSignedImages r (slope m r G) (value H) (weight H) := by
  obtain ⟨N,cut⟩ := boundedEmptyCut n (m+r) d b
  refine ⟨N,fun K _ p F cap coeff Q generic ↦ ?_⟩
  obtain ⟨D,nd,deg,empty⟩ := cut K p F cap coeff Q generic
  have h := unitSlopes_of_empty (m:=m) (r:=r) _ empty
  exact ⟨D,nd,deg,h,signedImages_of_unitSlopes _ _ _ _ h⟩

end DimensionGrowth.Fourier.ClosedIncidence
