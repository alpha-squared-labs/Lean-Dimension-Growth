/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAdicGenericOpen
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierStratumPolynomialTests
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface
import TauCeti.Algebra.MvPolynomial.Degrees
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionStrata
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.IteratedRefinement
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.GlobalStratification

/-! A fixed integral model of the coefficient system and the family admits
one finite stratification simultaneous in degree, dyadic precision and
specialization of its parameters, even to different residue characteristics. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf CategoryTheory.LAdicTower
namespace DimensionGrowth.Fourier
open scoped Classical
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A reduced scheme mapping into the set-theoretic image of an immersion
factors through the immersion. -/
theorem reduced_factorsThroughImmersion {X Y T : Scheme.{0}} (i : X ⟶ Y) [IsImmersion i]
    [IsReduced T] (a : T ⟶ Y) (sub : Set.range a ⊆ Set.range i) :
    ∃ t : T ⟶ X, t ≫ i = a := by
  have subset : Set.range i ⊆ Set.range i.coborderRange.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨i.liftCoborder y,congrArg (fun q : X ⟶ Y ↦ q y) i.liftCoborder_ι⟩
  let f := IsOpenImmersion.lift i.coborderRange.ι a (sub.trans subset)
  have fac : f ≫ i.coborderRange.ι = a := IsOpenImmersion.lift_fac _ _ _
  let j := i.liftCoborder
  have hf : Set.range f ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := sub (Set.mem_range_self x)
    refine ⟨y,i.coborderRange.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun v : X ⟶ Y ↦ v y) i.liftCoborder_ι).trans
      (hy.trans (congrArg (fun v : T ⟶ Y ↦ v x) fac).symm)
  obtain ⟨g,hg⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support j.ker f).mpr (by
    rw [Scheme.Hom.support_ker,j.isClosedEmbedding.isClosed_range.closure_eq]
    exact hf)
  refine ⟨g ≫ inv j.toImage,?_⟩
  calc (g ≫ inv j.toImage) ≫ i = ((g ≫ inv j.toImage) ≫ j) ≫ i.coborderRange.ι := by
        simp only [Category.assoc,show j ≫ i.coborderRange.ι = i from i.liftCoborder_ι]
       _ = a := by
        have eq : (g ≫ inv j.toImage) ≫ j = f := by
          calc _ = (g ≫ inv j.toImage) ≫ j.toImage ≫ j.imageι := congrArg ((g ≫ inv j.toImage) ≫ ·) j.toImage_imageι.symm
               _ = f := by simpa only [Category.assoc,IsIso.inv_hom_id_assoc] using hg
        rw [eq,fac]

variable (B : BigEtaleSite.{0})
private theorem qcqs (Y : B.Scheme) [IsNoetherian Y.obj] :
    CompactSpace (B.inclusion.obj Y) ∧ QuasiSeparatedSpace (B.inclusion.obj Y) :=
  have hn : IsNoetherian (B.inclusion.obj Y) := ‹IsNoetherian Y.obj›
  ⟨hn.toCompactSpace, @IsLocallyNoetherian.quasiSeparatedSpace _ hn.toIsLocallyNoetherian⟩

local notation "ad₂" => signedAdicGenericAdjoint B
local notation "ov₂" => signedAdicGenericOverSheafify B
local notation "sh₂" => signedAdicGenericSheafify B
local notation "inv₂" f:arg => @SmallEtale.LAdicSheaf.inverseImage B _ _ f 2 Nat.fact_prime_two (ad₂) (ov₂) (sh₂) _ _
local notation "im₂" f:arg => @LAdicSheaf.higherDirectImageShriek B 2 Nat.fact_prime_two (ad₂) (ov₂) (sh₂) _ _ _ _ f
local notation "dy" => ℤ_[2]
variable {X Y : B.Scheme} [hx : IsNoetherian X.obj] [IsNoetherian Y.obj]
  (g : X ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
  (G : LAdicSheaf.{0,1} B X 2)

/-- For an arbitrary reduced base change whose image lies in one piece of
this fixed stratification, the actual dyadic compact direct images of the
pulled back system are lisse in all degrees together. -/
theorem adicShriek_baseChangeStratification :
    ∃ s : ConstructibleStratification B Y ⊤, ∀ (i : Fin s.n) (V T : B.Scheme)
      [IsNoetherian V.obj] [IsReduced V.obj] [IsNoetherian T.obj] (v : V ⟶ Y) (a : T ⟶ X) (f : T ⟶ V)
      [LocallyOfFiniteType (B.inclusion.map f)] [QuasiCompact (B.inclusion.map f)] [IsSeparated (B.inclusion.map f)]
      (compact : CompactificationOf (Over.mk (B.inclusion.map f))),
      Set.range (B.inclusion.map v) ⊆ Set.range (B.inclusion.map (s.inclusion i)) →
      IsPullback (B.inclusion.map a) (B.inclusion.map f) (B.inclusion.map g) (B.inclusion.map v) →
      ∀ d : ℕ, ((im₂ f) compact ((inv₂ a) G) d).IsLisse := by
  obtain ⟨compY,sepY⟩ := qcqs B Y
  let : CompactSpace Y.obj := compY
  let : QuasiSeparatedSpace Y.obj := sepY
  obtain ⟨j,-⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace (B.inclusion.map g)
  let F := LAdicSheaf.flatModel B 2 G
  let Q := (LAdicSheaf.padicTower B X 2 F).obj (op 0)
  let H (s : ℤ) := (lowerShriekHomology (dy) (B.inclusion.map g) j s).obj Q
  have kill : 2^(0+1) • 𝟙 Q = 0 := LAdicSheaf.pow_nsmul_id_padicTower_obj B 2 F 0
  have hc (s : ℤ) : IsBigSiteConstructibleEtaleModule B Y (dy) (H s) :=
    lowerShriekConstructibilityInput B (B.inclusion.map g) j (dy) Q (LAdicSheaf.isConstructibleEtaleModule_padicTower F 0)
      (isTorsionEtaleModule_of_nsmul_id_eq_zero_typeZero Q _ (by decide : 0<2^(0+1)) kill) s
  obtain ⟨N,amp⟩ := exists_isZero_lowerShriekHomology_of_nsmul_id_eq_zero (dy) (B.inclusion.map g) j
  have each (d : Fin (N+1)) := (isConstructibleModuleSheaf_iff_exists_stratification B Y (dy) _).mp (hc d)
  choose t ht using each
  obtain ⟨s,refines⟩ := ConstructibleStratification.exists_refines_forall t
  refine ⟨s,fun i V T _ _ _ v a f _ _ _ compact inside sq d ↦ ?_⟩
  obtain ⟨_,_⟩ := qcqs B V
  let : IsReduced (B.inclusion.obj V) := ‹IsReduced V.obj›
  have immersion := s.isImmersion i
  obtain ⟨h,fac⟩ := reduced_factorsThroughImmersion (B.inclusion.map (s.inclusion i)) (B.inclusion.map v) inside
  let vh : V ⟶ s.piece i := ObjectProperty.homMk h
  have fac' : vh ≫ s.inclusion i = v := B.inclusion.map_injective fac
  apply LAdicSheaf.isLisse_higherDirectImageShriek_of_levelZero B 2 f compact ((inv₂ a) G) _ d
  intro z
  obtain ⟨bc⟩ := nonempty_lowerShriekHomology_inverseImage_iso (dy) sq j compact Q _ (by decide : 0<2^(0+1)) kill z
  have iso := (lowerShriekHomology (dy) (B.inclusion.map f) compact z).mapIso
    (LAdicSheaf.flatModelLevelZeroInverseImageIso B 2 a G) ≪≫ bc
  apply isFiniteTypeLocallyConstant_congr _ (dy) iso.symm
  by_cases range : 0 ≤ z ∧ z ≤ (N:ℤ)
  · let n : Fin (N+1) := ⟨z.toNat,by omega⟩
    obtain ⟨i',w,_,wi⟩ := refines n i
    have eq : (n.val:ℤ)=z := by dsimp [n];omega
    have hz := ht n i'
    rw [show v=(vh ≫ w) ≫ (t n).inclusion i' by rw [Category.assoc,wi,fac']]
    rw [←eq]
    exact isFiniteTypeLocallyConstant_etaleModuleInverseImage_comp _ _ (H n) hz
  · have die := amp Q _ (by decide : 0<2^(0+1)) kill z (by omega)
    let L := etaleModuleInverseImage.{0,0} (dy) (B.inclusion.map v)
    have := (etaleModuleInverseImageAdj.{0,0} (dy) (B.inclusion.map v)).isLeftAdjoint
    have : L.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
    exact isFiniteTypeLocallyConstant_congr _ (dy) (L.map_isZero die).isoZero.symm
      (isFiniteTypeLocallyConstant_zero _ (dy))

section FixedAffine
include hx
variable {R : Type} [CommRing R] [IsNoetherianRing R] (hR : B.Contains (Spec (.of R)))
local notation "Yᵣ" => B.obj _ hR
variable (g₀ : X ⟶ B.obj (Spec (.of R)) hR) [LocallyOfFiniteType (B.inclusion.map g₀)]
    [QuasiCompact (B.inclusion.map g₀)] [IsSeparated (B.inclusion.map g₀)]

/-- For one Noetherian affine family with a fixed integral coefficient
system, the bound is chosen before the residue characteristic, coefficient
specialization, and prime component. Any reduced parameter scheme mapping
to the selected principal open of that component has lisse compact direct
images in every degree and dyadic precision. -/
theorem adicShriek_polynomialComponentCut (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (φ : R →+* Poly K p), (∀ r, (φ r).totalDegree ≤ w r) →
      ∀ P : PrimeSpectrum (Poly K p), ∃ D : Poly K p, D ∉ P.asIdeal ∧ D.totalDegree ≤ N ∧
      ∀ (V T : B.Scheme) [IsNoetherian V.obj] [IsReduced V.obj] [IsNoetherian T.obj]
        (c : V.obj ⟶ Spec (.of (Poly K p))) (v : V ⟶ (Yᵣ)),
        B.inclusion.map v = c ≫ Spec.map (CommRingCat.ofHom φ) →
        (∀ z, P.asIdeal ≤ (c z).asIdeal ∧ D ∉ (c z).asIdeal) →
        ∀ (a : T ⟶ X) (f : T ⟶ V) [LocallyOfFiniteType (B.inclusion.map f)]
          [QuasiCompact (B.inclusion.map f)] [IsSeparated (B.inclusion.map f)]
          (compact : CompactificationOf (Over.mk (B.inclusion.map f))),
          IsPullback (B.inclusion.map a) (B.inclusion.map f) (B.inclusion.map g₀) (B.inclusion.map v) →
          ∀ d : ℕ, ((im₂ f) compact ((inv₂ a) G) d).IsLisse := by
  let : IsNoetherian (Yᵣ).obj := inferInstanceAs (IsNoetherian (Spec (.of R)))
  have strata := adicShriek_baseChangeStratification B g₀ G
  obtain ⟨s,onStratum⟩ := strata
  obtain ⟨N,cut⟩ := stratification_boundedComponent B hR s w
  refine ⟨N,fun K _ p φ cap P ↦ ?_⟩
  obtain ⟨i,D,nz,deg,inside⟩ := cut K p φ cap P
  refine ⟨D,nz,deg,fun V T _ _ _ c v coords on a f _ _ _ compact square d ↦
    onStratum i V T v a f compact ?_ square d⟩
  rintro _ ⟨z,rfl⟩
  exact (congrArg (fun k : V.obj ⟶ Spec (.of R) ↦ k z) coords).symm ▸ inside (c z) (on z).1 (on z).2
end FixedAffine

section IntegralCoefficients
include hx
variable {m : ℕ} (mem : B.Contains (Spec (.of (Poly ℤ m))))
local notation "Yₘ" => B.obj _ mem
variable (g₀ : X ⟶ B.obj (Spec (.of (Poly ℤ m))) mem) [LocallyOfFiniteType (B.inclusion.map g₀)]
    [QuasiCompact (B.inclusion.map g₀)] [IsSeparated (B.inclusion.map g₀)]

/-- For polynomial coefficient formats over the integers the sole degree
budget concerns the substituted coordinates. The bound works over every
field and on every prime component in any number of parameters. -/
theorem adicShriek_integralFormatCut (b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (t : Fin m → Poly K p), (∀ i, (t i).totalDegree ≤ b) →
      ∀ P : PrimeSpectrum (Poly K p), ∃ D : Poly K p, D ∉ P.asIdeal ∧ D.totalDegree ≤ N ∧
      complexity {z | MvPolynomial.eval z D ≠ 0} (p+(N+1)+1) ∧
      ∀ (V T : B.Scheme) [IsNoetherian V.obj] [IsReduced V.obj] [IsNoetherian T.obj]
        (c : V.obj ⟶ Spec (.of (Poly K p))) (v : V ⟶ (Yₘ)),
        B.inclusion.map v = c ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom K)) t)) →
        (∀ z, P.asIdeal ≤ (c z).asIdeal ∧ D ∉ (c z).asIdeal) →
        ∀ (a : T ⟶ X) (f : T ⟶ V) [LocallyOfFiniteType (B.inclusion.map f)]
          [QuasiCompact (B.inclusion.map f)] [IsSeparated (B.inclusion.map f)]
          (compact : CompactificationOf (Over.mk (B.inclusion.map f))),
          IsPullback (B.inclusion.map a) (B.inclusion.map f) (B.inclusion.map g₀) (B.inclusion.map v) →
          ∀ d : ℕ, ((im₂ f) compact ((inv₂ a) G) d).IsLisse := by
  obtain ⟨N,cut⟩ := adicShriek_polynomialComponentCut B G mem g₀ (fun F ↦ F.totalDegree*b)
  refine ⟨N,fun K _ p t ht P ↦ ?_⟩
  let φ := MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom K)) t
  obtain ⟨D,nz,deg,restrict⟩ := cut K p φ (fun F ↦
    MvPolynomial.totalDegree_eval₂_C_comp_le F (Int.castRingHom K) (fun i _ ↦ ht i)) P
  exact ⟨D,nz,deg,principalCut_complexity D deg,restrict⟩
end IntegralCoefficients

section Products
open BettiPhaseGraph EllipticArtinSchreier
open scoped TensorProduct
variable {k L A S : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
  [CommRing A] [Algebra L A] [Algebra.FiniteType L A] [IsNoetherianRing A] [Nontrivial A] [ConnectedSpace (Spec (.of A))]
  [CommRing S] [Algebra L S] [IsNoetherianRing S] [IsReduced S]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (P u : A) (unit : IsUnit u) (two : IsUnit (2:A))
  (x : GeometricPoint (Spec (.of A)))
  (hL : B.Contains (Spec (.of L))) (hA : B.Contains (Spec (.of A)))
  (hS : B.Contains (Spec (.of S))) (hT : B.Contains (Spec (.of (S ⊗[L] A))))
local notation "T₀" => S ⊗[L] A
local notation "U" => B.obj _ hA
local notation "Y₀" => B.obj _ hL
local notation "V" => B.obj _ hS
local notation "T" => B.obj _ hT
local notation "g₀" => (ObjectProperty.homMk (Spec.algebraMap L A) : (U) ⟶ (Y₀))
local notation "v₀" => (ObjectProperty.homMk (Spec.algebraMap L S) : (V) ⟶ (Y₀))
local notation "f₀" => (ObjectProperty.homMk (Spec.algebraMap S (T₀)) : (T) ⟶ (V))
local notation "inc" => (Algebra.TensorProduct.includeRight : A →ₐ[L] (T₀))
local notation "G₀" => signedOrderAdicSheaf (L:=L) ι ψ P u unit two x B hA
variable (e : (S ⊗[L] A) ≃ₐ[S] (S ⊗[L] A))
local notation "φ" => ((e.restrictScalars L).toAlgHom.comp (inc))
local notation "a₀" => (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (φ).toRingHom)) : (T) ⟶ (U))
local instance productShriekTensorNoeth : IsNoetherianRing (S ⊗[L] A) := Algebra.FiniteType.isNoetherianRing S _
local instance productShriekNoeth (D : Type) [CommRing D] [IsNoetherianRing D] (h : B.Contains (Spec (.of D))) :
    IsNoetherian (B.obj _ h).obj := inferInstanceAs (IsNoetherian (Spec (.of D)))
local instance productShriekRelativeType : LocallyOfFiniteType (B.inclusion.map (f₀)) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

include hL
/-- A parameter-dependent change of fibre coordinates in an arbitrary affine
product transports both phase and Kummer unit. Its actual signed adic compact
images are lisse on the whole reduced base in all degrees and precisions.
Thus the single principal cut is 1, uniformly in the finite fields, fibre
dimension, phases and coordinate changes. -/
theorem signedOrder_productAutomorphism_allLisse
    (compact : CompactificationOf (Over.mk (B.inclusion.map (f₀)))) (d : ℕ) :
    ((im₂ (f₀)) compact ((inv₂ (a₀)) (G₀)) d).IsLisse := by
  have : LocallyOfFiniteType (B.inclusion.map (g₀)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (B.inclusion.map (g₀)) := inferInstanceAs (QuasiCompact (Spec.algebraMap L A))
  have : IsSeparated (B.inclusion.map (g₀)) := inferInstanceAs (IsSeparated (Spec.algebraMap L A))
  have : QuasiCompact (B.inclusion.map (f₀)) := inferInstanceAs (QuasiCompact (Spec.algebraMap S (T₀)))
  have : IsSeparated (B.inclusion.map (f₀)) := inferInstanceAs (IsSeparated (Spec.algebraMap S (T₀)))
  obtain ⟨s,hs⟩ := adicShriek_baseChangeStratification B (g₀) (G₀)
  let y : (Y₀).obj := (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum L)
  obtain ⟨i,hy⟩ : ∃ i,y ∈ Set.range (B.inclusion.map (s.inclusion i)) :=
    Set.mem_iUnion.mp (s.covers ▸ Set.mem_univ y)
  let : IsReduced (V).obj := inferInstanceAs (IsReduced (Spec (.of S)))
  apply hs i (V) (T) (v₀) (a₀) (f₀) compact _ _ d
  · rintro z _
    exact (Ring.KrullDimLE.subsingleton_primeSpectrum L).elim y z ▸ hy
  · let b := Spec.map (CommRingCat.ofHom (inc).toRingHom)
    have sq : IsPullback b (Spec.algebraMap S (T₀)) (Spec.algebraMap L A) (Spec.algebraMap L S) :=
      (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct L S A)).flip
    let iso := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
    apply sq.of_iso' iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
      rw [Category.comp_id,←Spec.map_comp]
      rfl
    · change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
      rw [Category.comp_id,←Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext (fun q ↦ e.commutes q))
    · simp
    · simp

end Products

end DimensionGrowth.Fourier
