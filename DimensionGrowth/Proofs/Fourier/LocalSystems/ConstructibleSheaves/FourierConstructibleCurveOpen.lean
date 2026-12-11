/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionGenericFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents

/-! The original constructible fibre of dimension at most one as a cofinite
open subscheme of its reduced affine closure, with its original coordinates. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical
namespace DimensionGrowth.FourierConstructibleCurve
variable {k : Type} [Field k] {n : ℕ} (S : Set (Vec k n))
local notation "I" => vanishingIdeal k S
local notation "B" => Poly k n ⧸ I
local notation "Z" => zeroLocus k I

/-- Every omitted geometric point lies in a finite set, including at
intersections of different components. Isolated components are allowed. -/
theorem finite_boundary [IsAlgClosed k] (cx : ∃ b, complexity S b) (dim : affineDim S ≤ 1) :
    (Z \ S).Finite := by
  let M := (vanishingIdeal k S).minimalPrimes
  have : Finite M := ((vanishingIdeal k S).finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  have small (P : M) : (zeroLocus k P.val \ S).Finite := by
    have prime : P.val.IsPrime := P.property.isPrime
    let C := zeroLocus k P.val
    have ideal : vanishingIdeal k C = P.val :=
      (vanishingIdeal_zeroLocus_eq_radical _).trans prime.radical
    have bound : affineDim C ≤ 1 := by
      change ringKrullDim (_ ⧸ vanishingIdeal k C) ≤ 1
      rw [ideal]
      exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor P.property.le)
        (Ideal.Quotient.factor_surjective _)).trans dim
    obtain ⟨D,nonzero,uniform⟩ := constructible_constantOnPrimeOpen P.val prime cx
    have dense : vanishingIdeal k (S ∩ C) = P.val :=
      minimalComponent_intersection_ideal S P.val P.property
    obtain ⟨x,hs,on,live⟩ : ∃ x, x ∈ S ∧ x ∈ C ∧ eval x D ≠ 0 := by
      by_contra! none
      exact nonzero (dense ▸ (show D ∈ vanishingIdeal k (S ∩ C) from fun x hx ↦ none x hx.1 hx.2))
    by_contra infinite
    have full := infiniteSubset_dense_in_curve C (C \ S) (ideal.symm ▸ prime) bound
      Set.sdiff_subset (show (C \ S).Infinite from infinite)
    apply nonzero (ideal ▸ full ▸ (show D ∈ vanishingIdeal k (C \ S) from ?_))
    rintro y ⟨hy,out⟩
    by_contra off
    exact out ((uniform x on live y hy off).mp hs)
  apply (Set.finite_iUnion small).subset
  rintro x ⟨hx,out⟩
  obtain ⟨P,hP,below⟩ := Ideal.exists_minimalPrimes_le
    (show I ≤ vanishingIdeal k ({x} : Set (Vec k n)) from fun f hf ↦
      (mem_vanishingIdeal_singleton_iff x f).mpr (hx f hf))
  exact Set.mem_iUnion.mpr ⟨⟨P,hP⟩,fun f hf ↦ (mem_vanishingIdeal_singleton_iff x f).mp (below hf),out⟩

/-- The evaluation on the affine coordinate ring of the original closure. -/
def evaluation (x : Z) : B →ₐ[k] k :=
  Ideal.Quotient.liftₐ I (aeval x.val) x.property

theorem evaluation_mk (x : Z) (P : Poly k n) :
    evaluation S x (Ideal.Quotient.mk I P) = eval x.val P := rfl

/-- The closed point in the affine spectrum associated with an original coordinate tuple. -/
def affinePoint (x : Z) : PrimeSpectrum B :=
  ⟨RingHom.ker (evaluation S x).toRingHom, RingHom.ker_isPrime _⟩

theorem affinePoint_injective : Function.Injective (affinePoint S) := by
  intro x y same
  have eq := congrArg PrimeSpectrum.asIdeal same
  apply Subtype.ext
  funext i
  let P := X i - MvPolynomial.C (x.val i)
  have mem : Ideal.Quotient.mk I P ∈ (affinePoint S x).asIdeal := by
    change eval x.val P = 0
    simp [P]
  rw [eq] at mem
  change eval y.val P = 0 at mem
  exact (sub_eq_zero.mp (by simpa only [P,map_sub,eval_X,eval_C] using mem)).symm

private theorem closedPoint (x : Z) : IsClosed ({affinePoint S x} : Set (PrimeSpectrum B)) :=
  (affinePoint S x).isClosed_singleton_iff_isMaximal.mpr
    (RingHom.ker_isMaximal_of_surjective (evaluation S x).toRingHom
      (fun a ↦ ⟨algebraMap k B a,(evaluation S x).commutes a⟩))

def boundaryPoints : Set (PrimeSpectrum B) :=
  affinePoint S '' {x : Z | x.val ∉ S}

private theorem finite_omitted (h : (Z \ S).Finite) : (boundaryPoints S).Finite := by
  apply Set.Finite.image
  exact (h.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    fun x hx ↦ ⟨x.property,hx⟩

/-- Retain every generic point and remove precisely the omitted evaluation points. -/
def domainOpen [IsAlgClosed k] (cx : ∃ b, complexity S b) (dim : affineDim S ≤ 1) :
    (Spec (.of B)).Opens :=
  ⟨(boundaryPoints S)ᶜ, (show IsClosed (boundaryPoints S) from by
    rw [← Set.biUnion_of_singleton (boundaryPoints S)]
    apply (finite_omitted S (finite_boundary S cx dim)).isClosed_biUnion
    rintro _ ⟨y,_,rfl⟩
    exact closedPoint S y).isOpen_compl⟩

variable [IsAlgClosed k] (cx : ∃ b, complexity S b) (dim : affineDim S ≤ 1)
local notation "V" => domainOpen S cx dim

/-- The complement is finite in the entire prime spectrum. -/
theorem domainOpen_cofinite : (Set.range (V).ι)ᶜ.Finite := by
  rw [Scheme.Opens.range_ι]
  change (boundaryPoints S)ᶜᶜ.Finite
  rw [compl_compl]
  exact finite_omitted S (finite_boundary S cx dim)

theorem affinePoint_mem (x : Z) : affinePoint S x ∈ V ↔ x.val ∈ S := by
  change (affinePoint S x ∉ affinePoint S '' {y : Z | y.val ∉ S}) ↔ _
  constructor
  · intro inside
    by_contra off
    exact inside ⟨x,off,rfl⟩
  · rintro on ⟨y,out,same⟩
    exact out (affinePoint_injective S same ▸ on)

/-- The open immersion is dominant on every component of the original closure. -/
theorem domainOpen_dominant : IsDominant (V).ι := by
  let U : Set (PrimeSpectrum B) := (boundaryPoints S)ᶜ
  have eq : PrimeSpectrum.vanishingIdeal U = ⊥ := by
    apply bot_unique
    intro t ht
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective t
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    let y : Z := ⟨x,zeroLocus_vanishingIdeal_le S hx⟩
    exact (PrimeSpectrum.mem_vanishingIdeal ..).mp ht (affinePoint S y)
      ((affinePoint_mem S cx dim y).mpr hx)
  constructor
  rw [denseRange_iff_closure_range,Scheme.Opens.range_ι]
  change closure U = (Set.univ : Set (PrimeSpectrum B))
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,eq,PrimeSpectrum.zeroLocus_bot]

omit [IsAlgClosed k] in
theorem evaluation_image (x : Z) :
    Spec.map (CommRingCat.ofHom (evaluation S x).toRingHom) (IsLocalRing.closedPoint k) =
      affinePoint S x := by
  apply PrimeSpectrum.ext
  change Ideal.comap _ (IsLocalRing.maximalIdeal k) = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- The morphism of schemes evaluating the original array at a point of the mask. -/
def point (x : S) : Spec (.of k) ⟶ (V).toScheme := by
  let y : Z := ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩
  apply IsOpenImmersion.lift (V).ι (Spec.map (CommRingCat.ofHom (evaluation S y).toRingHom))
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨t,rfl⟩
  rw [Subsingleton.elim t (IsLocalRing.closedPoint k),evaluation_image]
  exact (affinePoint_mem S cx dim y).mpr x.property

theorem point_ι (x : S) : point S cx dim x ≫ (V).ι =
    Spec.map (CommRingCat.ofHom (evaluation S ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩).toRingHom) :=
  IsOpenImmersion.lift_fac ..

/-- Structure morphism to the geometric coefficient field. -/
def structureMap : (V).toScheme ⟶ Spec (.of k) :=
  (V).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k B))

theorem point_over (x : S) : point S cx dim x ≫ structureMap S cx dim = 𝟙 _ := by
  rw [structureMap,← Category.assoc,point_ι,← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  ext r
  change evaluation S _ (algebraMap k B r) = r
  exact (evaluation S _).commutes r

/-- Coordinates identify the points of the prescribed constructible set with
all scheme-theoretic sections of its open model over the coefficient field. -/
def pointEquiv : S ≃ {s : Spec (.of k) ⟶ (V).toScheme // s ≫ structureMap S cx dim = 𝟙 _} := by
  apply Equiv.ofBijective (fun x ↦ ⟨point S cx dim x, point_over S cx dim x⟩)
  constructor
  · intro x y eq
    have same := congrArg (fun s : {s : Spec (.of k) ⟶ (V).toScheme // s ≫ structureMap S cx dim = 𝟙 _} ↦
      (s.val ≫ (V).ι) (IsLocalRing.closedPoint k)) eq
    change (point S cx dim x ≫ _) _ = (point S cx dim y ≫ _) _ at same
    rw [point_ι,point_ι,evaluation_image,evaluation_image] at same
    exact Subtype.ext (congrArg (fun t : Z ↦ t.val) (affinePoint_injective S same))
  · rintro ⟨u,over⟩
    let φ := (Spec.preimage (u ≫ (V).ι)).hom
    have image : Spec.map (CommRingCat.ofHom φ) = u ≫ (V).ι := Spec.map_preimage _
    have eq : Spec.map (CommRingCat.ofHom (algebraMap k B) ≫ CommRingCat.ofHom φ) =
        Spec.map (𝟙 (CommRingCat.of k)) := by
      rw [Spec.map_comp,image,Spec.map_id,Category.assoc]
      exact over
    have base : φ.comp (algebraMap k B) = RingHom.id k :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
    let a : B →ₐ[k] k := { φ with commutes' := fun r ↦ DFunLike.congr_fun base r }
    let q := Ideal.Quotient.mkₐ k I
    let x (i : Fin n) := a (q (X i))
    have agrees : aeval (R := k) x = a.comp q := by ext i; simp [x]
    let y : Z := ⟨x,fun f hf ↦ (DFunLike.congr_fun agrees f).trans (by
      change a (q f) = 0
      rw [show q f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero])⟩
    have read : (evaluation S y).toRingHom = φ := by
      apply RingHom.ext
      intro t
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective t
      exact DFunLike.congr_fun agrees f
    have on : y.val ∈ S := by
      apply (affinePoint_mem S cx dim y).mp
      rw [← evaluation_image,read,image]
      exact (u (IsLocalRing.closedPoint k)).property
    refine ⟨⟨y.val,on⟩,Subtype.ext ?_⟩
    apply (cancel_mono (V).ι).mp
    exact (point_ι S cx dim _).trans ((congrArg (fun a : B →+* k ↦ Spec.map (CommRingCat.ofHom a)) read).trans image)

theorem pointEquiv_apply (x : S) : (pointEquiv S cx dim x).val = point S cx dim x := rfl

/-- Restrict the polynomial on the original affine closure to its constructible open fibre. -/
def phase (P : Poly k n) : (V).toScheme ⟶ Spec (.of (Polynomial k)) :=
  (V).ι ≫ Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (Ideal.Quotient.mk I P)).toRingHom)

theorem point_phase (x : S) (P : Poly k n) :
    point S cx dim x ≫ phase S cx dim P =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (eval x.val P)).toRingHom) := by
  rw [phase,← Category.assoc,point_ι,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change evaluation S _ (Polynomial.aeval _ (Polynomial.C r)) = Polynomial.aeval _ (Polynomial.C r)
    simp
  · change evaluation S _ (Polynomial.aeval _ Polynomial.X) = Polynomial.aeval _ Polynomial.X
    rw [Polynomial.aeval_X,Polynomial.aeval_X,evaluation_mk]

end DimensionGrowth.FourierConstructibleCurve
