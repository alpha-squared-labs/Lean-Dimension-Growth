/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! The nondegenerate zero locus of a finite system on a smooth ambient
algebra has open image in the base. The local differential calculation
is adapted from TauCeti.RingTheory.Kaehler.FormallyEtale and
TauCeti.RingTheory.MvPolynomial.Ideal, revision 76161b5b. -/

@[expose] public noncomputable section

namespace DimensionGrowth.CurveInterpolation

open MvPolynomial Module TensorProduct KaehlerDifferential AlgebraicGeometry CategoryTheory

private lemma contactKernelConst (A σ : Type*) [CommRing A] :
    RingHom.ker (constantCoeff (σ := σ) (R := A)) = idealOfVars σ A := by
  ext p
  rw [RingHom.mem_ker, ← pow_one (idealOfVars σ A), mem_pow_idealOfVars_iff', constantCoeff_eq]
  simp [Finsupp.degree_eq_zero_iff]

private lemma contactMapVars {A W σ : Type*} [CommRing A] [CommRing W] [Algebra A W] (g : σ → W) :
    (idealOfVars σ A).map (aeval g) = Ideal.span (Set.range g) := by
  rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def, aeval_X]

variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]

section Basis

variable [Algebra.FormallyEtale S T]

/-- The `T`-basis of `Ω[T⁄R]` induced by an `S`-basis of `Ω[S⁄R]`, when `T` is formally étale
over `S`. Its vectors are the images of the given ones under `KaehlerDifferential.map`, as
recorded in `TauCeti.kaehlerBasisOfFormallyEtale_apply`. -/
def kaehlerBasisOfFormallyEtale {ι : Type*} (b : Basis ι S Ω[S⁄R]) : Basis ι T Ω[T⁄R] :=
  (b.baseChange T).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T)

@[simp]
theorem kaehlerBasisOfFormallyEtale_apply {ι : Type*} (b : Basis ι S Ω[S⁄R]) (i : ι) :
    kaehlerBasisOfFormallyEtale R S T b i = KaehlerDifferential.map R R S T (b i) := by
  simp [kaehlerBasisOfFormallyEtale, KaehlerDifferential.mapBaseChange_tmul]

/-- The coordinates of the image of `ω ∈ Ω[S⁄R]` in the induced basis of `Ω[T⁄R]` are the images
of the coordinates of `ω`. -/
@[simp]
theorem kaehlerBasisOfFormallyEtale_repr_map {ι : Type*} (b : Basis ι S Ω[S⁄R]) (ω : Ω[S⁄R])
    (i : ι) :
    (kaehlerBasisOfFormallyEtale R S T b).repr (map R R S T ω) i = algebraMap S T (b.repr ω i) := by
  have : map R R S T ω = tensorKaehlerEquivOfFormallyEtale R S T (1 ⊗ₜ ω) := by
    simp [mapBaseChange_tmul]
  simp [kaehlerBasisOfFormallyEtale, -tensorKaehlerEquivOfFormallyEtale_apply, this,
    Algebra.smul_def]

/-- The determinant, in the induced basis of `Ω[T⁄R]`, of the images of differentials of `S` is
the image of their determinant in the original basis. -/
theorem kaehlerBasisOfFormallyEtale_det_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι S Ω[S⁄R]) (v : ι → Ω[S⁄R]) :
    (kaehlerBasisOfFormallyEtale R S T b).det (fun i ↦ map R R S T (v i)) =
      algebraMap S T (b.det v) := by
  simp only [Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]

end Basis

variable {R S T}

/-- If `T` is formally smooth over `R` and `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is bijective, then `T` is
formally étale over `S`. -/
theorem formallyEtale_of_bijective_mapBaseChange [Algebra.FormallySmooth R T]
    (h : Function.Bijective (mapBaseChange R S T)) : Algebra.FormallyEtale S T := by
  refine ⟨subsingleton_of_forall_eq 0 fun x ↦ ?_, subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  · -- `Ω[T⁄R] → Ω[T⁄S]` is onto, and its kernel is the image of `T ⊗[S] Ω[S⁄R]`, which is all.
    obtain ⟨y, rfl⟩ := map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  · -- `δ` vanishes since `mapBaseChange` is injective, so `x` comes from `H¹(L_{T/R}) = 0`.
    have hδ : Algebra.H1Cotangent.δ R S T x = 0 := (map_eq_zero_iff _ h.1).mp <|
      (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T _).mpr ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R S T x).mp hδ
    rw [Subsingleton.elim y 0, map_zero]

/-- The map `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is bijective when it carries the base change of a basis of
`Ω[S⁄R]` to a basis of `Ω[T⁄R]`. -/
theorem bijective_mapBaseChange_of_basis {ι : Type*} (bS : Basis ι S Ω[S⁄R])
    (bT : Basis ι T Ω[T⁄R]) (h : ∀ i, map R R S T (bS i) = bT i) :
    Function.Bijective (mapBaseChange R S T) := by
  have : mapBaseChange R S T = ((bS.baseChange T).equiv bT (Equiv.refl ι)).toLinearMap :=
    (bS.baseChange T).ext fun i ↦ by
      simp only [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply]
      simpa using h i
  rw [this]
  exact LinearEquiv.bijective _

/-- **The Jacobian criterion for étaleness.** If `T` is smooth over `R` and the differentials
`d aᵢ` of elements `aᵢ` of `T` form a basis of `Ω[T⁄R]`, then `T` is étale over the
polynomial ring `R[Xᵢ]` via `Xᵢ ↦ aᵢ`. The index type is then automatically finite unless `T` is
trivial. -/
theorem etale_aeval_of_basis [Algebra.Smooth R T] {ι : Type*} (a : ι → T)
    (b : Basis ι T Ω[T⁄R]) (hb : ∀ i, b i = D R T (a i)) :
    (MvPolynomial.aeval (R := R) a).toRingHom.Etale := by
  let := (MvPolynomial.aeval (R := R) a).toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) T := .of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.FormallyEtale (MvPolynomial ι R) T :=
    formallyEtale_of_bijective_mapBaseChange <|
      bijective_mapBaseChange_of_basis (mvPolynomialBasis R ι) b fun i ↦ by
        rw [mvPolynomialBasis_apply, map_D, hb, RingHom.algebraMap_toAlgebra]
        simp
  have : Algebra.FinitePresentation (MvPolynomial ι R) T := by
    by_cases hT : Subsingleton T
    · -- the zero ring is the quotient of `R[Xᵢ]` by the unit ideal
      exact .of_surjective (f := Algebra.ofId (MvPolynomial ι R) T)
        (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
        (by rw [RingHom.ker_eq_top_of_subsingleton]; exact Ideal.fg_top _)
    · have := not_subsingleton_iff_nontrivial.mp hT
      have : Finite ι := Module.Finite.finite_basis b
      exact .of_restrict_scalars_finitePresentation R _ _
  exact RingHom.etale_algebraMap.mpr ⟨inferInstance, inferInstance⟩

/-- **The common zero locus of étale coordinates is étale over the base.** If `W` is smooth over
`A` and the differentials of `x : ι → W` form a basis of `Ω[W⁄A]`, then `W ⧸ (x)` is étale over
`A`. It is the base change of the étale map `A[Xᵢ] → W`, `Xᵢ ↦ xᵢ`
(`etale_aeval_of_basis`), along `A[Xᵢ] → A[Xᵢ] ⧸ (Xᵢ) ≃ A`. -/
theorem etale_quotient_span_range {A W : Type*} [CommRing A] [CommRing W] [Algebra A W]
    [Algebra.Smooth A W] {ι : Type*} {x : ι → W}
    (b : Basis ι W Ω[W⁄A]) (hb : ∀ i, b i = D A W (x i)) :
    Algebra.Etale A (W ⧸ Ideal.span (Set.range x)) := by
  let R := MvPolynomial ι A
  let _ : Algebra R W := (aeval x).toRingHom.toAlgebra
  have : Algebra.Etale R W := RingHom.etale_algebraMap.mp (etale_aeval_of_basis x b hb)
  have : IsScalarTower A R W := .of_algebraMap_eq fun a ↦ (aeval_C x a).symm
  let J := idealOfVars ι A
  -- `R ⧸ (X) ≃ A` through the constant coefficient.
  let c : R →ₐ[A] A := { constantCoeff with commutes' := constantCoeff_C ι }
  have hc : J = RingHom.ker c := (contactKernelConst A ι).symm
  have : Algebra.Etale A (R ⧸ J) := .of_equiv ((Ideal.quotientEquivAlgOfEq A hc).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := c) (g := C) (constantCoeff_C ι))).symm
  -- `W ⧸ (X) W` is the base change of `W` along `R → R ⧸ (X)`. This is stated over an arbitrary
  -- base ring, so that the instances on `R ⧸ J` are those of a quotient of a commutative ring.
  have hbase (R : Type _) [CommRing R] [Algebra R W] [Algebra.Etale R W] (J : Ideal R) :
      Algebra.Etale (R ⧸ J) (W ⧸ J.map (algebraMap R W)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W J).symm
  have := hbase R J
  have : IsScalarTower A (R ⧸ J) (W ⧸ J.map (algebraMap R W)) :=
    .of_algebraMap_eq (R := A) (S := R ⧸ J) fun a ↦ by
      rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap,
        IsScalarTower.algebraMap_apply A R W, Ideal.Quotient.algebraMap_quotient_map_quotient]
  have : Algebra.Etale A (W ⧸ J.map (algebraMap R W)) := .comp A (R ⧸ J) _
  -- `(X) W = (x)`.
  refine .of_equiv (Ideal.quotientEquivAlgOfEq A (I := J.map (algebraMap R W)) ?_)
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, Ideal.map_coe,
    contactMapVars]


section Locus

variable {A W ι : Type} [CommRing A] [CommRing W] [Algebra A W] [Algebra.Smooth A W]
  [Fintype ι] [DecidableEq ι] (b : Basis ι W Ω[W⁄A]) (F : ι → W)

/-- The determinant of the conormal equations relative to the chosen coordinates. -/
def contactDifferentialDet : W := b.det fun i ↦ D A W (F i)

private abbrev L := Localization.Away (contactDifferentialDet b F)
private abbrev Q := L b F ⧸ Ideal.span (Set.range (fun i ↦ algebraMap W (L b F) (F i)))

/-- After inverting the differential determinant, the common zero scheme
is étale over the base. -/
private theorem etaleContactQuotient : Algebra.Etale A (Q b F) := by
  let t := contactDifferentialDet b F
  let b' := kaehlerBasisOfFormallyEtale A W (L b F) b
  have det : b'.det (fun i ↦ D A (L b F) (algebraMap W _ (F i))) = algebraMap W (L b F) t := by
    rw [show t = b.det (fun i ↦ D A W (F i)) from rfl, ← kaehlerBasisOfFormallyEtale_det_map]
    congr 1
    ext i
    simp
  obtain ⟨hli,hspan⟩ := b'.is_basis_iff_det.mpr (det ▸ IsLocalization.Away.algebraMap_isUnit t)
  have : Algebra.Smooth A (L b F) := .comp A W _
  exact etale_quotient_span_range (.mk hli hspan.ge) fun i ↦ by simp

/-- The geometric base points over which the prescribed equations have
a common zero with nonzero differential determinant constitute an open.
This works for smooth charts described intrinsically, including étale
covers of polynomial coordinate spaces. -/
theorem exists_open_smooth_contact_fibres : ∃ V : (Spec (.of A)).Opens,
    ∀ {k : Type} [Field k] [IsAlgClosed k] (φ : A →+* k),
      Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint k) ∈ V ↔
      ∃ ψ : W →+* k, ψ.comp (algebraMap A W) = φ ∧
        (∀ i, ψ (F i) = 0) ∧ ψ (contactDifferentialDet b F) ≠ 0 := by
  let Q' := Q b F
  let π := Spec.map (CommRingCat.ofHom (algebraMap A Q'))
  have : Algebra.Etale A Q' := etaleContactQuotient b F
  have : Etale π := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  refine ⟨⟨Set.range π,π.isOpenMap.isOpen_range⟩,?_⟩
  intro k _ _ φ
  change _ ∈ Set.range π ↔ _
  rw [← π.exists_comp_eq_iff_mem_range]
  constructor
  · rintro ⟨z,hz⟩
    let θ := (Spec.preimage z).hom
    let ψ := θ.comp (algebraMap W Q')
    have comp : θ.comp (algebraMap A Q') = φ := by
      have h := congrArg Spec.preimage hz
      simp only [π,Spec.preimage_comp,Spec.preimage_map] at h
      exact congrArg CommRingCat.Hom.hom h
    refine ⟨ψ,?_,?_,?_⟩
    · rw [← comp]
      ext a
      exact congrArg θ (IsScalarTower.algebraMap_apply A W Q' a).symm
    · intro i
      change θ (Ideal.Quotient.mk _ (algebraMap W (L b F) (F i))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)),map_zero]
    · exact ((IsLocalization.Away.algebraMap_isUnit (S := L b F) (contactDifferentialDet b F)).map
        (θ.comp (algebraMap (L b F) Q'))).ne_zero
  · rintro ⟨ψ,comp,zero,nonzero⟩
    let θ : L b F →+* k := IsLocalization.Away.lift (contactDifferentialDet b F) (g := ψ)
      (isUnit_iff_ne_zero.mpr nonzero)
    have van (i : ι) : θ (algebraMap W (L b F) (F i)) = 0 := by
      rw [IsLocalization.Away.lift_eq]; exact zero i
    let liftQ : Q' →+* k := Ideal.Quotient.lift _ θ
      (fun _ ha ↦ RingHom.mem_ker.mp (Ideal.span_le.mpr (Set.range_subset_iff.mpr
        fun i ↦ RingHom.mem_ker.mpr (van i)) ha))
    refine ⟨Spec.map (CommRingCat.ofHom liftQ),?_⟩
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    ext a
    change θ (algebraMap W (L b F) (algebraMap A W a)) = φ a
    rw [IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun comp a

/-- The same open-image assertion restricted to a prescribed principal
open of the ambient space. This allows auxiliary nonvanishing conditions
on the moving marked points and their common section. -/
theorem exists_open_smooth_contact_fibres_away (h : W) : ∃ V : (Spec (.of A)).Opens,
    ∀ {k : Type} [Field k] [IsAlgClosed k] (φ : A →+* k),
      Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint k) ∈ V ↔
      ∃ ψ : W →+* k, ψ.comp (algebraMap A W) = φ ∧
        (∀ i, ψ (F i) = 0) ∧ ψ (contactDifferentialDet b F) ≠ 0 ∧ ψ h ≠ 0 := by
  let T := Localization.Away h
  have : Algebra.Smooth A T := .comp A W T
  let b' := kaehlerBasisOfFormallyEtale A W T b
  let F' (i : ι) := algebraMap W T (F i)
  have det : contactDifferentialDet b' F' = algebraMap W T (contactDifferentialDet b F) := by
    rw [contactDifferentialDet,contactDifferentialDet,← kaehlerBasisOfFormallyEtale_det_map]
    congr 1
    ext i
    simp [F']
  obtain ⟨V,hV⟩ := exists_open_smooth_contact_fibres b' F'
  refine ⟨V,fun φ ↦ ?_⟩
  rw [hV]
  constructor
  · rintro ⟨θ,base,zero,nonzero⟩
    refine ⟨θ.comp (algebraMap W T),?_,zero,?_,((IsLocalization.Away.algebraMap_isUnit h).map θ).ne_zero⟩
    · rw [← base]
      ext a
      exact congrArg θ (IsScalarTower.algebraMap_apply A W T a).symm
    · change θ (algebraMap W T (contactDifferentialDet b F)) ≠ 0
      rwa [← det]
  · rintro ⟨ψ,base,zero,nondet,nonzero⟩
    let θ : T →+* _ := IsLocalization.Away.lift h (g := ψ) (isUnit_iff_ne_zero.mpr nonzero)
    have extW (a : W) : θ (algebraMap W T a) = ψ a := IsLocalization.Away.lift_eq _ _ _
    refine ⟨θ,?_,fun i ↦ (extW _).trans (zero i),?_⟩
    · ext a
      exact (congrArg θ (IsScalarTower.algebraMap_apply A W T a)).trans
        ((extW _).trans (RingHom.congr_fun base a))
    · rwa [det,extW]

end Locus

end DimensionGrowth.CurveInterpolation
